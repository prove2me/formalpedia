-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.prop_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T12:40:56.040997+00:00
-- url     : https://prove2.me/submissions/a46b1040-160d-4c44-a012-082047b48dfd

import Definitions.hex_5b.hex_51.Def_TFIMPhaseDiagram_Classical_sampling

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.S15
open MatMulTimeLP
attribute [local instance] Classical.propDecidable

lemma unif_lt (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : MatMulTimeLP.uniform01 {u | u < c} = ENNReal.ofReal c := by
  unfold MatMulTimeLP.uniform01
  rw [Measure.restrict_apply (measurableSet_lt measurable_id measurable_const : MeasurableSet {u : ℝ | u < c})]
  have : {u : ℝ | u < c} ∩ Set.Icc 0 1 = Set.Ico 0 c := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨h, h', by linarith⟩
  rw [this, Real.volume_Ico, sub_zero]

lemma unif_ge (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : MatMulTimeLP.uniform01 {u | c ≤ u} = ENNReal.ofReal (1 - c) := by
  unfold MatMulTimeLP.uniform01
  rw [Measure.restrict_apply (measurableSet_le measurable_const measurable_id : MeasurableSet {u : ℝ | c ≤ u})]
  have : {u : ℝ | c ≤ u} ∩ Set.Icc 0 1 = Set.Icc c 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Icc]

/-- the set of uniforms producing the spin `b` against threshold `c` -/
def Ival (b : Bool) (c : ℝ) : Set ℝ := if b then {u | u < c} else {u | c ≤ u}

lemma Ival_meas (b : Bool) (c : ℝ) : MeasurableSet (Ival b c) := by
  unfold Ival; cases b
  · exact measurableSet_Ici
  · exact measurableSet_Iio

lemma decide_iff (u c : ℝ) (b : Bool) : decide (u - c < 0) = b ↔ u ∈ Ival b c := by
  unfold Ival
  cases b <;> simp [sub_neg]

def pval (b : Bool) (c : ℝ) : ℝ := if b then c else 1 - c

lemma unif_Ival (b : Bool) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    MatMulTimeLP.uniform01 (Ival b c) = ENNReal.ofReal (pval b c) := by
  unfold Ival pval; cases b
  · exact unif_ge c h0 h1
  · exact unif_lt c h0 h1

lemma tape_box (M : ℕ) (t : Fin M → ℕ) (ht : Function.Injective t) (I : Fin M → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) :
    tapeLaw {ω : Tape | ∀ k, (ω (t k)).2 ∈ I k} = ∏ k, MatMulTimeLP.uniform01 (I k) := by
  classical
  set T : ℕ → Set (ℝ × ℝ) := fun j => {p | ∀ k, t k = j → p.2 ∈ I k} with hT
  have hset : {ω : Tape | ∀ k, (ω (t k)).2 ∈ I k} = Set.pi (↑(Finset.univ.image t)) T := by
    ext ω
    constructor
    · intro h j hj
      intro k hk
      rw [← hk]; exact h k
    · intro h k
      have hj : t k ∈ (↑(Finset.univ.image t) : Set ℕ) := by simp
      exact h (t k) hj k rfl
  have hTk : ∀ k, T (t k) = Set.univ ×ˢ I k := by
    intro k; ext p
    simp only [hT, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · intro h; exact h k rfl
    · intro h k' hk'; rw [ht hk']; exact h
  have hTm : ∀ j ∈ Finset.univ.image t, MeasurableSet (T j) := by
    intro j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    rw [hTk]; exact MeasurableSet.univ.prod (hI k)
  have h := Measure.infinitePi_pi (μ := fun _ : ℕ => (gaussianReal 0 1).prod MatMulTimeLP.uniform01) hTm
  rw [hset, tapeLaw]
  erw [h]
  rw [Finset.prod_image (fun a _ b _ h => ht h)]
  apply Finset.prod_congr rfl
  intro k _
  rw [hTk, Measure.prod_prod, measure_univ, one_mul]

section Chain
variable {M : ℕ}

/-- prefix marginal of a weight -/
def mrg (w : Spins M → ℝ) (j : ℕ) (s : Spins M) : ℝ :=
  ∑ s' : Spins M, if (∀ i : Fin M, i.val < j → s' i = s i) then w s' else 0

def setAt (s : Spins M) (k : Fin M) (b : Bool) : Spins M := Function.update s k b

lemma mrg_zero (w : Spins M → ℝ) (s : Spins M) : mrg w 0 s = ∑ s', w s' := by
  unfold mrg; simp

lemma mrg_full (w : Spins M → ℝ) (s : Spins M) : mrg w M s = w s := by
  unfold mrg
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    rw [if_neg]
    intro h; exact hs' (funext fun i => h i i.isLt)
  · simp

lemma mrg_nonneg (w : Spins M → ℝ) (hw : ∀ s, 0 ≤ w s) (j : ℕ) (s : Spins M) : 0 ≤ mrg w j s :=
  Finset.sum_nonneg fun s' _ => by split_ifs <;> simp [hw]

lemma mrg_split (w : Spins M → ℝ) (k : Fin M) (s : Spins M) :
    mrg w k.val s = mrg w (k.val + 1) (setAt s k true) + mrg w (k.val + 1) (setAt s k false) := by
  unfold mrg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s' _
  by_cases hp : ∀ i : Fin M, i.val < k.val → s' i = s i
  · rw [if_pos hp]
    cases hk : s' k
    · rw [if_neg, if_pos, zero_add]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [setAt, Function.update_of_ne (fun e => by rw [e] at h; exact lt_irrefl _ h)]; exact hp i h
        · have : i = k := Fin.ext h
          subst this; simp [setAt, hk]
      · intro h
        have := h k (Nat.lt_succ_self _)
        simp [setAt, hk] at this
    · rw [if_pos, if_neg, add_zero]
      · intro h
        have := h k (Nat.lt_succ_self _)
        simp [setAt, hk] at this
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [setAt, Function.update_of_ne (fun e => by rw [e] at h; exact lt_irrefl _ h)]; exact hp i h
        · have : i = k := Fin.ext h
          subst this; simp [setAt, hk]
  · rw [if_neg hp, if_neg, if_neg, add_zero]
    · intro h; apply hp; intro i hi
      have := h i (Nat.lt_succ_of_lt hi)
      rwa [setAt, Function.update_of_ne (fun e => by rw [e] at hi; exact lt_irrefl _ hi)] at this
    · intro h; apply hp; intro i hi
      have := h i (Nat.lt_succ_of_lt hi)
      rwa [setAt, Function.update_of_ne (fun e => by rw [e] at hi; exact lt_irrefl _ hi)] at this

lemma mrg_setAt_self (w : Spins M → ℝ) (k : Fin M) (s : Spins M) :
    mrg w (k.val + 1) (setAt s k (s k)) = mrg w (k.val + 1) s := by
  simp [setAt]

lemma mrg_congr (w : Spins M → ℝ) (j : ℕ) (s t : Spins M) (h : ∀ i : Fin M, i.val < j → s i = t i) :
    mrg w j s = mrg w j t := by
  unfold mrg
  apply Finset.sum_congr rfl
  intro s' _
  congr 1
  apply propext
  constructor
  · intro h' i hi; rw [h' i hi, h i hi]
  · intro h' i hi; rw [h' i hi, ← h i hi]

lemma mrg_mono (w : Spins M → ℝ) (hw : ∀ s, 0 ≤ w s) (k : Fin M) (s : Spins M) :
    mrg w (k.val + 1) s ≤ mrg w k.val s := by
  rw [mrg_split w k s]
  cases h : s k
  · have : setAt s k false = s := by rw [← h]; simp [setAt]
    rw [this]; linarith [mrg_nonneg w hw (k.val+1) (setAt s k true)]
  · have : setAt s k true = s := by rw [← h]; simp [setAt]
    rw [this]; linarith [mrg_nonneg w hw (k.val+1) (setAt s k false)]

def cond (w : Spins M → ℝ) (k : Fin M) (s : Spins M) : ℝ :=
  mrg w (k.val + 1) (setAt s k true) / mrg w k.val s

/-- chain rule: the product of the sampler's conditional probabilities is the normalized weight -/
lemma chain_prod (w : Spins M → ℝ) (hw : ∀ s, 0 ≤ w s) (hZ : 0 < ∑ s, w s)
    (c : Fin M → Spins M → ℝ) (hc : ∀ k s, 0 < mrg w k.val s → c k s = cond w k s) (s : Spins M) :
    ∏ k, pval (s k) (c k s) = w s / ∑ s', w s' := by
  -- P_j = prod over k < j
  have key : ∀ j : ℕ, j ≤ M →
      ∏ k ∈ Finset.univ.filter (fun k : Fin M => k.val < j), pval (s k) (c k s) = mrg w j s / ∑ s', w s' := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [mrg_zero, hZ.ne']
    | succ j ih =>
      intro hj
      set k : Fin M := ⟨j, hj⟩ with hk
      have hfil : Finset.univ.filter (fun i : Fin M => i.val < j + 1) =
          insert k (Finset.univ.filter (fun i : Fin M => i.val < j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hk]
        constructor
        · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (h | h)
          · rw [h]; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt h
      rw [hfil, Finset.prod_insert (by simp [hk]), ih (Nat.le_of_succ_le hj)]
      have hsplit := mrg_split w k s
      have hpos := mrg_nonneg w hw j s
      rcases hpos.lt_or_eq with hpos | hzero
      · rw [hc k s hpos]
        unfold cond pval
        have hkj : k.val = j := rfl
        rw [hkj] at hsplit ⊢
        cases h : s k
        · have : setAt s k false = s := by rw [← h]; simp [setAt]
          rw [this] at hsplit
          simp only [Bool.false_eq_true, if_false]
          field_simp
          linarith
        · have : setAt s k true = s := by rw [← h]; simp [setAt]
          rw [this]
          simp only [if_true]
          field_simp
      · have h1 : mrg w (j+1) s = 0 := by
          have := mrg_mono w hw k s
          have h0 := mrg_nonneg w hw (j+1) s
          simp only [hk] at this
          linarith
        rw [← hzero, h1]; simp
  have := key M le_rfl
  rw [mrg_full] at this
  rw [← this]
  congr 1
  ext k; simp [k.isLt]

end Chain

section Law
variable {M : ℕ}

lemma pval_nonneg (b : Bool) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ pval b c := by
  unfold pval; split_ifs <;> linarith

lemma finiteLaw_single (q : Spins M → ℝ) (s : Spins M) :
    finiteLaw q {s} = ENNReal.ofReal (q s) := by
  unfold finiteLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single s]
  · simp
  · intro x _ hx
    simp [Measure.dirac_apply' _ (measurableSet_singleton s)]
    right; exact Pi.single_eq_of_ne hx _
  · simp

lemma preimage_eq (t : Fin M → ℕ) (c : Fin M → Spins M → ℝ)
    (hpre : ∀ k s s', (∀ j : Fin M, j.val < k.val → s j = s' j) → c k s = c k s')
    (out : Tape → Spins M) (hout : ∀ ω k, out ω k = decide ((ω (t k)).2 - c k (out ω) < 0))
    (s : Spins M) :
    out ⁻¹' {s} = {ω : Tape | ∀ k, (ω (t k)).2 ∈ Ival (s k) (c k s)} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · intro h k
    rw [← decide_iff, ← h]
    exact (hout ω k).symm
  · intro h
    have key : ∀ n : ℕ, ∀ k : Fin M, k.val = n → out ω k = s k := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro k hk
        have hpref : ∀ j : Fin M, j.val < k.val → out ω j = s j := fun j hj =>
          ih j.val (hk ▸ hj) j rfl
        rw [hout ω k, hpre k (out ω) s hpref, decide_iff]
        exact h k
    funext k
    exact key k.val k rfl

end Law

section Law2
variable {M : ℕ}

lemma law_of_seq (t : Fin M → ℕ) (ht : Function.Injective t) (c : Fin M → Spins M → ℝ)
    (hc0 : ∀ k s, 0 ≤ c k s) (hc1 : ∀ k s, c k s ≤ 1)
    (hpre : ∀ k s s', (∀ j : Fin M, j.val < k.val → s j = s' j) → c k s = c k s')
    (out : Tape → Spins M) (hout : ∀ ω k, out ω k = decide ((ω (t k)).2 - c k (out ω) < 0))
    (hm : Measurable out) :
    tapeLaw.map out = finiteLaw (fun s => ∏ k, pval (s k) (c k s)) := by
  apply Measure.ext_iff_singleton.2
  intro s
  rw [Measure.map_apply hm (measurableSet_singleton s), finiteLaw_single,
    preimage_eq t c hpre out hout s, tape_box M t ht _ (fun k => Ival_meas _ _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => pval_nonneg _ _ (hc0 k s) (hc1 k s))]
  apply Finset.prod_congr rfl
  intro k _
  exact unif_Ival _ _ (hc0 k s) (hc1 k s)

end Law2

section Hidden
variable {M : ℕ}

def sp (s : Spins M) (k : ℕ) : Bool := if h : k < M then s ⟨k, h⟩ else false

variable (F : ℕ → Bool → Bool → Bool → ℝ) (Lst : Bool → Bool → ℝ) (x0 : Bool → Bool)
  (g : ℕ → Bool → Bool → Bool → Bool)

def hid (s : Spins M) : ℕ → Bool
  | 0 => x0 (sp s 0)
  | k + 1 => g k (hid s k) (sp s k) (sp s (k + 1))

def beta (M : ℕ) (k : ℕ) (a x : Bool) : ℝ :=
  if h : k + 1 < M then ∑ b : Bool, F k x a b * beta M (k + 1) b (g k x a b) else Lst a x
termination_by M - k

def wgt (s : Spins M) : ℝ :=
  (∏ k ∈ Finset.range (M - 1), F k (hid x0 g s k) (sp s k) (sp s (k + 1))) *
    Lst (sp s (M - 1)) (hid x0 g s (M - 1))

def pre (s : Spins M) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k - 1), F j (hid x0 g s j) (sp s j) (sp s (j + 1))

lemma hid_congr (s s' : Spins M) (j : ℕ) (h : ∀ i ≤ j, sp s i = sp s' i) :
    hid x0 g s j = hid x0 g s' j := by
  induction j with
  | zero => simp [hid, h 0 le_rfl]
  | succ j ih =>
    simp only [hid]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h j (Nat.le_succ j), h (j+1) le_rfl]

lemma sp_setAt_ne (s : Spins M) (k : Fin M) (b : Bool) (i : ℕ) (hi : i ≠ k.val) :
    sp (setAt s k b) i = sp s i := by
  unfold sp setAt
  split_ifs with h
  · rw [Function.update_of_ne]; intro e; apply hi; rw [← e]
  · rfl

lemma sp_setAt_eq (s : Spins M) (k : Fin M) (b : Bool) : sp (setAt s k b) k.val = b := by
  unfold sp setAt; simp

lemma beta_last (a x : Bool) (hM : 1 ≤ M) : beta F Lst g M (M - 1) a x = Lst a x := by
  rw [beta]; rw [dif_neg (by omega)]

lemma beta_step (k : ℕ) (hk : k + 1 < M) (a x : Bool) :
    beta F Lst g M k a x = ∑ b : Bool, F k x a b * beta F Lst g M (k + 1) b (g k x a b) := by
  rw [beta]; rw [dif_pos hk]

/-- the message identity: prefix marginal = prefix product × backward message -/
lemma mrg_msg (hM : 1 ≤ M) (s : Spins M) : ∀ k : ℕ, 1 ≤ k → k ≤ M →
    mrg (wgt F Lst x0 g) k s = pre F x0 g s k * beta F Lst g M (k - 1) (sp s (k - 1)) (hid x0 g s (k - 1)) := by
  intro k hk1 hkM
  -- backward induction on d = M - k
  obtain ⟨d, rfl⟩ : ∃ d, k = M - d := ⟨M - k, by omega⟩
  induction d generalizing s with
  | zero =>
    rw [Nat.sub_zero, mrg_full, beta_last F Lst g _ _ hM]
    rfl
  | succ d ih =>
    have hkM' : M - (d + 1) < M := by omega
    set k := M - (d + 1) with hk
    have hk1' : k + 1 = M - d := by omega
    set kk : Fin M := ⟨k, hkM'⟩
    rw [show k = kk.val from rfl, mrg_split]
    have e : ∀ b : Bool, mrg (wgt F Lst x0 g) (kk.val + 1) (setAt s kk b) =
        pre F x0 g s k * (F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) b *
          beta F Lst g M k b (g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) b)) := by
      intro b
      have h1 := ih (setAt s kk b) (by omega) (by omega)
      rw [← hk1'] at h1
      simp only [show kk.val = k from rfl]
      rw [h1, show k + 1 - 1 = k by omega]
      have hk1'' : 1 ≤ k := by omega
      have hpref : ∀ i ≤ k - 1, sp (setAt s kk b) i = sp s i := by
        intro i hi
        apply sp_setAt_ne
        show i ≠ k
        omega
      have hk0 : k = (k - 1) + 1 := by omega
      have hsb : sp (setAt s kk b) k = b := sp_setAt_eq s kk b
      have hhid : hid x0 g (setAt s kk b) k = g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) b := by
        conv_lhs => rw [hk0]
        simp only [hid]
        rw [hid_congr x0 g _ s (k-1) hpref, hpref (k-1) le_rfl, ← hk0, hsb]
      rw [hsb, hhid]
      -- prefix products
      have hpre : pre F x0 g (setAt s kk b) (k + 1) =
          pre F x0 g s k * F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) b := by
        unfold pre
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, Finset.prod_range_succ]
        congr 1
        · apply Finset.prod_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hid_congr x0 g _ s j (fun i hi => hpref i (by omega)), hpref j (by omega),
            hpref (j+1) (by omega)]
        · rw [hid_congr x0 g _ s (k-1) hpref, hpref (k-1) le_rfl, ← hk0, hsb]
      rw [hpre]; ring
    rw [e true, e false]
    have hstep := beta_step (M := M) F Lst g (k - 1) (by omega) (sp s (k - 1)) (hid x0 g s (k - 1))
    rw [show k - 1 + 1 = k by omega] at hstep
    rw [hstep, Fintype.sum_bool]
    ring

lemma mrg_zero_msg (hM : 1 ≤ M) (s : Spins M) :
    mrg (wgt F Lst x0 g) 0 s = ∑ b : Bool, beta F Lst g M 0 b (x0 b) := by
  have h0 : 0 < M := hM
  set kk : Fin M := ⟨0, h0⟩
  rw [show (0:ℕ) = kk.val from rfl, mrg_split, Fintype.sum_bool]
  have e : ∀ b, mrg (wgt F Lst x0 g) (kk.val + 1) (setAt s kk b) = beta F Lst g M 0 b (x0 b) := by
    intro b
    rw [mrg_msg F Lst x0 g hM _ (kk.val + 1) (by simp) (by show 0 + 1 ≤ M; omega)]
    have hsb : sp (setAt s kk b) 0 = b := sp_setAt_eq s kk b
    show pre F x0 g (setAt s kk b) (0 + 1) * beta F Lst g M 0 (sp (setAt s kk b) 0)
      (hid x0 g (setAt s kk b) 0) = _
    simp only [pre, Nat.add_sub_cancel, Finset.range_zero, Finset.prod_empty, one_mul, hid]
    rw [hsb]
  rw [e, e]

end Hidden

section Hidden2
variable {M : ℕ}
variable (F : ℕ → Bool → Bool → Bool → ℝ) (Lst : Bool → Bool → ℝ) (x0 : Bool → Bool)
  (g : ℕ → Bool → Bool → Bool → Bool)

lemma pref_setAt (s : Spins M) (kk : Fin M) (b : Bool) (hk : 1 ≤ kk.val) :
    ∀ i ≤ kk.val - 1, sp (setAt s kk b) i = sp s i := by
  intro i hi; apply sp_setAt_ne; omega

lemma hid_setAt (s : Spins M) (kk : Fin M) (b : Bool) (hk : 1 ≤ kk.val) :
    hid x0 g (setAt s kk b) kk.val =
      g (kk.val - 1) (hid x0 g s (kk.val - 1)) (sp s (kk.val - 1)) b := by
  have hpref := pref_setAt s kk b hk
  have hk0 : kk.val = (kk.val - 1) + 1 := by omega
  have hsb : sp (setAt s kk b) kk.val = b := sp_setAt_eq s kk b
  conv_lhs => rw [hk0]
  simp only [hid]
  rw [hid_congr x0 g _ s (kk.val-1) hpref, hpref (kk.val-1) le_rfl, ← hk0, hsb]

lemma pre_setAt (s : Spins M) (kk : Fin M) (b : Bool) (hk : 1 ≤ kk.val) :
    pre F x0 g (setAt s kk b) (kk.val + 1) =
      pre F x0 g s kk.val * F (kk.val - 1) (hid x0 g s (kk.val - 1)) (sp s (kk.val - 1)) b := by
  have hpref := pref_setAt s kk b hk
  have hk0 : kk.val = (kk.val - 1) + 1 := by omega
  have hsb : sp (setAt s kk b) kk.val = b := sp_setAt_eq s kk b
  unfold pre
  rw [show kk.val + 1 - 1 = (kk.val - 1) + 1 by omega, Finset.prod_range_succ]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hid_congr x0 g _ s j (fun i hi => hpref i (by omega)), hpref j (by omega),
      hpref (j+1) (by omega)]
  · rw [hid_congr x0 g _ s (kk.val-1) hpref, hpref (kk.val-1) le_rfl, ← hk0, hsb]

def cab (M : ℕ) (k : ℕ) (s : Spins M) : ℝ :=
  if k = 0 then beta F Lst g M 0 true (x0 true) /
      (beta F Lst g M 0 true (x0 true) + beta F Lst g M 0 false (x0 false))
  else F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) true *
      beta F Lst g M k true (g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) true) /
    (F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) true *
      beta F Lst g M k true (g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) true) +
     F (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) false *
      beta F Lst g M k false (g (k - 1) (hid x0 g s (k - 1)) (sp s (k - 1)) false))

lemma cond_eq_cab (hM : 1 ≤ M) (kk : Fin M) (s : Spins M)
    (hpos : 0 < mrg (wgt F Lst x0 g) kk.val s) :
    cond (wgt F Lst x0 g) kk s = cab F Lst x0 g M kk.val s := by
  unfold cond cab
  by_cases hk : kk.val = 0
  · rw [if_pos hk]
    have e1 := mrg_msg F Lst x0 g hM (setAt s kk true) (kk.val + 1) (by omega) (by omega)
    rw [hk] at hpos e1 ⊢
    rw [mrg_zero_msg F Lst x0 g hM, Fintype.sum_bool]
    rw [e1]
    have hsb : sp (setAt s kk true) 0 = true := by rw [← hk]; exact sp_setAt_eq s kk true
    simp only [pre, Nat.add_sub_cancel, Finset.range_zero, Finset.prod_empty, one_mul, hid, hsb]
  · rw [if_neg hk]
    have hk1 : 1 ≤ kk.val := by omega
    have e1 := mrg_msg F Lst x0 g hM (setAt s kk true) (kk.val + 1) (by omega) (by omega)
    have e2 := mrg_msg F Lst x0 g hM s kk.val hk1 kk.isLt.le
    rw [e1, e2, Nat.add_sub_cancel, sp_setAt_eq, hid_setAt x0 g s kk true hk1,
      pre_setAt F x0 g s kk true hk1]
    rw [e2] at hpos
    have hstep := beta_step (M := M) F Lst g (kk.val - 1) (by omega) (sp s (kk.val - 1))
      (hid x0 g s (kk.val - 1))
    rw [show kk.val - 1 + 1 = kk.val by omega] at hstep
    rw [hstep, Fintype.sum_bool] at hpos ⊢
    have hpre0 : pre F x0 g s kk.val ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
    rw [mul_assoc, mul_div_mul_left _ _ hpre0]

end Hidden2

section Glue
variable {M : ℕ}
variable (F : ℕ → Bool → Bool → Bool → ℝ) (Lst : Bool → Bool → ℝ) (x0 : Bool → Bool)
  (g : ℕ → Bool → Bool → Bool → Bool)

lemma beta_nonneg (hF : ∀ k x a b, 0 ≤ F k x a b) (hL : ∀ a x, 0 ≤ Lst a x) :
    ∀ k a x, 0 ≤ beta F Lst g M k a x := by
  have key : ∀ d k a x, M - k = d → 0 ≤ beta F Lst g M k a x := by
    intro d
    induction d with
    | zero => intro k a x hd; rw [beta, dif_neg (by omega)]; exact hL a x
    | succ d ih =>
      intro k a x hd
      rw [beta]
      split_ifs with h
      · exact Finset.sum_nonneg fun b _ => mul_nonneg (hF _ _ _ _) (ih (k+1) _ _ (by omega))
      · exact hL a x
  exact fun k a x => key (M - k) k a x rfl

lemma div_add_le_one (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ p / (p + q) ∧ p / (p + q) ≤ 1 := by
  constructor
  · positivity
  · rcases (add_nonneg hp hq).lt_or_eq with h | h
    · rw [div_le_one h]; linarith
    · rw [← h, div_zero]; norm_num

lemma cab_bounds (hF : ∀ k x a b, 0 ≤ F k x a b) (hL : ∀ a x, 0 ≤ Lst a x) (k : ℕ) (s : Spins M) :
    0 ≤ cab F Lst x0 g M k s ∧ cab F Lst x0 g M k s ≤ 1 := by
  have hb := beta_nonneg (M := M) F Lst g hF hL
  unfold cab
  split_ifs
  · exact div_add_le_one _ _ (hb _ _ _) (hb _ _ _)
  · exact div_add_le_one _ _ (mul_nonneg (hF _ _ _ _) (hb _ _ _)) (mul_nonneg (hF _ _ _ _) (hb _ _ _))

lemma cab_prefix (k : Fin M) (s s' : Spins M) (h : ∀ j : Fin M, j.val < k.val → s j = s' j) :
    cab F Lst x0 g M k.val s = cab F Lst x0 g M k.val s' := by
  unfold cab
  split_ifs with hk
  · rfl
  · have hsp : ∀ i ≤ k.val - 1, sp s i = sp s' i := by
      intro i hi
      unfold sp
      have hiM : i < M := by omega
      rw [dif_pos hiM, dif_pos hiM]
      exact h ⟨i, hiM⟩ (by simp; omega)
    rw [hid_congr x0 g s s' (k.val - 1) hsp, hsp (k.val - 1) le_rfl]

/-- the law of any sampler realizing the conditionals `cab` is the normalized weight -/
theorem sampler_law (hM : 1 ≤ M) (hF : ∀ k x a b, 0 ≤ F k x a b) (hL : ∀ a x, 0 ≤ Lst a x)
    (hZ : 0 < ∑ s : Spins M, wgt F Lst x0 g s)
    (t : Fin M → ℕ) (ht : Function.Injective t) (out : Tape → Spins M)
    (hout : ∀ ω k, out ω k = decide ((ω (t k)).2 - cab F Lst x0 g M k.val (out ω) < 0))
    (hm : Measurable out) :
    tapeLaw.map out = finiteLaw (normalize (wgt F Lst x0 g)) := by
  have hw : ∀ s : Spins M, 0 ≤ wgt F Lst x0 g s := by
    intro s; unfold wgt
    exact mul_nonneg (Finset.prod_nonneg fun k _ => hF _ _ _ _) (hL _ _)
  rw [law_of_seq t ht (fun k s => cab F Lst x0 g M k.val s)
    (fun k s => (cab_bounds F Lst x0 g hF hL k s).1) (fun k s => (cab_bounds F Lst x0 g hF hL k s).2)
    (fun k s s' h => cab_prefix F Lst x0 g k s s' h) out hout hm]
  congr 1
  funext s
  rw [chain_prod (wgt F Lst x0 g) hw hZ (fun k s => cab F Lst x0 g M k.val s)
    (fun k s hpos => (cond_eq_cab F Lst x0 g hM k s hpos).symm) s]
  rfl

end Glue

section Weights
variable {M : ℕ}

def ff : Field → Bool → ℝ
  | .finite v, a => Real.exp (v * spin a)
  | .plus, a => if a then 0 else 1
  | .minus, a => if a then 1 else 0

lemma ff_nonneg (f : Field) (a : Bool) : 0 ≤ ff f a := by
  cases f <;> cases a <;> simp [ff, (Real.exp_pos _).le]

def fterm (f : Field) (a : Bool) : ℝ := match f with | .finite v => v * spin a | _ => 0

lemma prod_ff (w : Fin M → Field) (s : Spins M) :
    ∏ k, ff (w k) (s k) = if compatible w s then Real.exp (fieldEnergy w s) else 0 := by
  split_ifs with hc
  · unfold fieldEnergy
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    have hk := hc k
    cases hw : w k with
    | finite v => simp [ff]
    | plus =>
      rw [hw] at hk; simp only at hk
      simp [ff, hk]
    | minus =>
      rw [hw] at hk; simp only at hk
      simp [ff, hk]
  · unfold compatible at hc
    push_neg at hc
    obtain ⟨k, hk⟩ := hc
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    cases hw : w k with
    | finite v => rw [hw] at hk; simp at hk
    | plus =>
      rw [hw] at hk; simp only at hk
      simp [ff, hk]
    | minus =>
      rw [hw] at hk; simp only at hk
      simp [ff]; simpa using hk

def phiF (w : Fin M → Field) (k : ℕ) (a : Bool) : ℝ := if h : k < M then ff (w ⟨k, h⟩) a else 0
def Eab (Es Ed : ℕ → ℝ) (k : ℕ) (a b : Bool) : ℝ := if a = b then Es k else Ed k

def Fc (w : Fin M → Field) (Es Ed : ℕ → ℝ) (k : ℕ) (_x a b : Bool) : ℝ := phiF w k a * Eab Es Ed k a b
def Lc (w : Fin M → Field) (Es Ed : ℕ → ℝ) (a x : Bool) : ℝ := phiF w (M - 1) a * Eab Es Ed (M - 1) a x
def x0c : Bool → Bool := id
def gc : ℕ → Bool → Bool → Bool → Bool := fun _ x _ _ => x

def Fj (w : Fin M → Field) (k : ℕ) (x a b : Bool) : ℝ :=
  phiF w k a * (if x = false ∨ a = b then 1 else 0)
def Lj (w : Fin M → Field) (a _x : Bool) : ℝ := phiF w (M - 1) a
def x0j : Bool → Bool := fun _ => false
def gj : ℕ → Bool → Bool → Bool → Bool := fun _ x a b => x || (a != b)

lemma sp_fin (s : Spins M) (k : Fin M) : sp s k.val = s k := by
  unfold sp; rw [dif_pos k.isLt]

lemma prod_range_fin (f : ℕ → ℝ) : ∏ k ∈ Finset.range M, f k = ∏ k : Fin M, f k.val :=
  (Fin.prod_univ_eq_prod_range f M).symm

/-- the cyclic product over `range (M-1)` plus the closing edge -/
lemma cyc_prod (hM : 1 ≤ M) (G : ℕ → Bool → Bool → ℝ) (s : Spins M) :
    (∏ k ∈ Finset.range (M - 1), G k (sp s k) (sp s (k + 1))) * G (M - 1) (sp s (M - 1)) (sp s 0) =
      ∏ k : Fin M, G k.val (s k) (s (next k)) := by
  have hR : ∏ k : Fin M, G k.val (s k) (s (next k)) =
      ∏ k ∈ Finset.range M, G k (sp s k) (sp s ((k + 1) % M)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => G k (sp s k) (sp s ((k + 1) % M)))]
    apply Finset.prod_congr rfl
    intro k _
    rw [sp_fin]
    congr 1
    unfold sp next
    rw [dif_pos (Nat.mod_lt _ k.pos)]
  rw [hR]
  have hsucc := Finset.prod_range_succ (fun k => G k (sp s k) (sp s ((k + 1) % M))) (M - 1)
  rw [show M - 1 + 1 = M by omega] at hsucc
  rw [hsucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_self]

end Weights

section Weights2
variable {M : ℕ}

lemma hid_cyc (s : Spins M) (k : ℕ) : hid x0c gc s k = sp s 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [hid, gc]; exact ih

lemma phiF_fin (w : Fin M → Field) (k : Fin M) (a : Bool) : phiF w k.val a = ff (w k) a := by
  unfold phiF; rw [dif_pos k.isLt]

lemma wgt_cyc (hM : 1 ≤ M) (w : Fin M → Field) (Es Ed : ℕ → ℝ) (s : Spins M) :
    wgt (Fc w Es Ed) (Lc w Es Ed) x0c gc s =
      (∏ k, ff (w k) (s k)) * ∏ k : Fin M, Eab Es Ed k.val (s k) (s (next k)) := by
  unfold wgt
  simp only [hid_cyc, Fc, Lc]
  have := cyc_prod hM (fun k a b => phiF w k a * Eab Es Ed k a b) s
  beta_reduce at this
  rw [this, Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro k _; rw [phiF_fin]

lemma eab_exp (Kn : ℕ → ℝ) (k : ℕ) (a b : Bool) :
    Eab (fun k => Real.exp (Kn k)) (fun k => Real.exp (-Kn k)) k a b =
      Real.exp (Kn k * spin a * spin b) := by
  unfold Eab spin
  cases a <;> cases b <;> simp

lemma wgt_cycleWeight (hM : 1 ≤ M) (K : Fin M → ℝ) (w : Fin M → Field) (s : Spins M) :
    cycleWeight K w s = wgt (Fc w (fun k => Real.exp (if h : k < M then K ⟨k, h⟩ else 0))
      (fun k => Real.exp (-(if h : k < M then K ⟨k, h⟩ else 0))) ) (Lc w (fun k => Real.exp (if h : k < M then K ⟨k, h⟩ else 0))
      (fun k => Real.exp (-(if h : k < M then K ⟨k, h⟩ else 0)))) x0c gc s := by
  rw [wgt_cyc hM, prod_ff]
  simp only [eab_exp]
  rw [← Real.exp_sum]
  unfold cycleWeight cycleEnergy
  split_ifs with hc
  · rw [← Real.exp_add, add_comm]
    congr 2
    apply Finset.sum_congr rfl
    intro k _; rw [dif_pos k.isLt]
  · simp

lemma const_iff (hM : 1 ≤ M) (s : Spins M) :
    (∀ k : Fin M, s k = s (next k)) ↔ ∃ u, s = fun _ => u := by
  constructor
  · intro h
    refine ⟨s ⟨0, hM⟩, funext fun k => ?_⟩
    have key : ∀ n (hn : n < M), s ⟨n, hn⟩ = s ⟨0, hM⟩ := by
      intro n
      induction n with
      | zero => intro hn; rfl
      | succ n ih =>
        intro hn
        have := h ⟨n, by omega⟩
        unfold next at this
        simp only [Nat.mod_eq_of_lt hn] at this
        rw [← this, ih]
    exact key k.val k.isLt
  · rintro ⟨u, rfl⟩ k; rfl

lemma wgt_zero_false (hM : 1 ≤ M) (w : Fin M → Field) (s : Spins M) :
    pathCycleWeight 0 false w s = 1 / 2 * wgt (Fc w (fun _ => 1) (fun _ => 0))
      (Lc w (fun _ => 1) (fun _ => 0)) x0c gc s := by
  rw [wgt_cyc hM, prod_ff]
  have hE : ∏ k : Fin M, Eab (fun _ => (1:ℝ)) (fun _ => 0) k.val (s k) (s (next k)) =
      if ∃ u, s = fun _ => u then 1 else 0 := by
    split_ifs with h
    · obtain ⟨u, rfl⟩ := h
      apply Finset.prod_eq_one; intro k _; simp [Eab]
    · rw [← const_iff hM] at h
      push_neg at h
      obtain ⟨k, hk⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [Eab, hk]
  rw [hE]
  unfold pathCycleWeight zeroCycleBase
  simp only [if_true, Bool.false_eq_true, if_false]
  have hsum : (∑ u : Bool, if s = (fun _ => u) then (1:ℝ) else 0) = if ∃ u, s = fun _ => u then 1 else 0 := by
    split_ifs with h
    · obtain ⟨u, rfl⟩ := h
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro e
        have := congrFun e ⟨0, hM⟩
        exact hb this.symm
      · simp
    · push_neg at h
      exact Finset.sum_eq_zero fun u _ => if_neg (h u)
  rw [hsum]
  split_ifs <;> ring

end Weights2

section Jump
variable {M : ℕ}

lemma hid_jump (s : Spins M) (k : ℕ) :
    hid x0j gj s k = true ↔ ∃ j < k, sp s j ≠ sp s (j + 1) := by
  induction k with
  | zero => simp [hid, x0j]
  | succ k ih =>
    simp only [hid, gj, Bool.or_eq_true, bne_iff_ne, ne_eq, ih]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact Or.inl ⟨j, hj, h⟩
      · subst hj; exact Or.inr h

def jumpOK (s : Spins M) : Prop :=
  ∀ k, k + 1 < M → (hid x0j gj s k = false ∨ sp s k = sp s (k + 1))

lemma oneJump_sp (u : Bool) (r : Fin M) (k : ℕ) (hk : k < M) :
    sp (oneJump u r) k = if k < r.val + 1 then u else !u := by
  unfold sp oneJump; rw [dif_pos hk]

lemma jumpOK_oneJump (u : Bool) (r : Fin M) : jumpOK (oneJump u r) := by
  intro k hk
  by_cases hkr : k < r.val
  · right
    rw [oneJump_sp u r k (by omega), oneJump_sp u r (k+1) hk, if_pos (by omega), if_pos (by omega)]
  · by_cases hkr' : k = r.val
    · left
      rw [Bool.eq_false_iff]
      intro h
      rw [hid_jump] at h
      obtain ⟨j, hj, hne⟩ := h
      apply hne
      rw [oneJump_sp u r j (by omega), oneJump_sp u r (j+1) (by omega), if_pos (by omega), if_pos (by omega)]
    · right
      rw [oneJump_sp u r k (by omega), oneJump_sp u r (k+1) hk, if_neg (by omega), if_neg (by omega)]

lemma oneJump_inj (hM : 1 ≤ M) (u u' : Bool) (r r' : Fin M) (h : oneJump u r = oneJump u' r') :
    u = u' ∧ r = r' := by
  have h0 := congrFun h ⟨0, hM⟩
  simp only [oneJump, show (0:ℕ) < r.val + 1 by omega, show (0:ℕ) < r'.val + 1 by omega,
    if_true] at h0
  refine ⟨h0, ?_⟩
  subst h0
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := congrFun h ⟨r.val + 1, by omega⟩
    simp only [oneJump, lt_irrefl, if_false, show r.val + 1 < r'.val + 1 by omega, if_true] at this
    cases u <;> simp at this
  · have := congrFun h ⟨r'.val + 1, by omega⟩
    simp only [oneJump, lt_irrefl, if_false, show r'.val + 1 < r.val + 1 by omega, if_true] at this
    cases u <;> simp at this

lemma exists_oneJump (hM : 1 ≤ M) (s : Spins M) (hs : jumpOK s) : ∃ u r, s = oneJump u r := by
  classical
  by_cases hj : ∃ j, j + 1 < M ∧ sp s j ≠ sp s (j + 1)
  · let r := Nat.find hj
    have hr := Nat.find_spec hj
    have hmin : ∀ j < r, ¬ (j + 1 < M ∧ sp s j ≠ sp s (j + 1)) := fun j hj' => Nat.find_min hj hj'
    have hrM : r < M := by omega
    refine ⟨sp s 0, ⟨r, hrM⟩, ?_⟩
    -- before r: constant
    have hb : ∀ k ≤ r, sp s k = sp s 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have := hmin k (by omega)
        push_neg at this
        rw [← this (by omega), ih (by omega)]
    -- after r: constant
    have ha : ∀ k, r < k → k < M → sp s k = sp s (r + 1) := by
      intro k hk hkM
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
        · rw [← ih hk' (by omega)]
          rcases hs k hkM with h | h
          · exfalso
            rw [Bool.eq_false_iff, Ne, hid_jump] at h
            exact h ⟨r, hk', hr.2⟩
          · exact h.symm
        · rw [hk']
    funext k
    rw [← sp_fin s k]
    unfold oneJump
    simp only
    split_ifs with hk
    · exact hb k.val (by omega)
    · rw [ha k.val (by omega) k.isLt, ← hb r le_rfl]
      have := hr.2
      revert this
      cases sp s r <;> cases sp s (r + 1) <;> simp
  · push_neg at hj
    refine ⟨sp s 0, ⟨M - 1, by omega⟩, ?_⟩
    have hb : ∀ k < M, sp s k = sp s 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [← hj k hk, ih (by omega)]
    funext k
    rw [← sp_fin s k]
    unfold oneJump
    rw [if_pos (by simp; omega)]
    exact hb k.val k.isLt

lemma jump_prod (hM : 1 ≤ M) (s : Spins M) :
    (∏ k ∈ Finset.range (M - 1), (if hid x0j gj s k = false ∨ sp s k = sp s (k + 1) then (1:ℝ) else 0)) =
      ∑ u : Bool, ∑ r : Fin M, (if s = oneJump u r then (1:ℝ) else 0) := by
  classical
  by_cases hs : jumpOK s
  · obtain ⟨u, r, rfl⟩ := exists_oneJump hM s hs
    rw [Finset.prod_eq_one (fun k hk => if_pos (hs k (by rw [Finset.mem_range] at hk; omega)))]
    rw [Finset.sum_eq_single u, Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      rw [if_neg]; intro h; exact hr' (oneJump_inj hM _ _ _ _ h).2.symm
    · simp
    · intro u' _ hu'
      apply Finset.sum_eq_zero
      intro r' _
      rw [if_neg]; intro h; exact hu' (oneJump_inj hM _ _ _ _ h).1.symm
    · simp
  · unfold jumpOK at hs
    push_neg at hs
    obtain ⟨k, hk, h1, h2⟩ := hs
    rw [Finset.prod_eq_zero (i := k) (by rw [Finset.mem_range]; omega) (by rw [if_neg]; push_neg; exact ⟨h1, h2⟩)]
    symm
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro r _
    rw [if_neg]
    rintro rfl
    rcases jumpOK_oneJump u r k hk with h | h
    · exact h1 h
    · exact h2 h

end Jump

section Jump2
variable {M : ℕ}

lemma wgt_zero_true (hM : 1 ≤ M) (w : Fin M → Field) (s : Spins M) :
    pathCycleWeight 0 true w s = 1 / (2 * M) * wgt (Fj w) (Lj w) x0j gj s := by
  have hw : wgt (Fj w) (Lj w) x0j gj s = (∏ k, ff (w k) (s k)) *
      ∏ k ∈ Finset.range (M - 1), (if hid x0j gj s k = false ∨ sp s k = sp s (k + 1) then (1:ℝ) else 0) := by
    unfold wgt Fj Lj
    rw [Finset.prod_mul_distrib]
    have hsucc := Finset.prod_range_succ (fun k => phiF w k (sp s k)) (M - 1)
    rw [show M - 1 + 1 = M by omega] at hsucc
    have hfin : ∏ k, ff (w k) (s k) = ∏ k ∈ Finset.range M, phiF w k (sp s k) := by
      rw [prod_range_fin]; apply Finset.prod_congr rfl; intro k _; rw [phiF_fin, sp_fin]
    rw [hfin, hsucc]; ring
  rw [hw, jump_prod hM, prod_ff]
  unfold pathCycleWeight zeroCycleBase
  simp only [if_true]
  split_ifs <;> ring

end Jump2

end TFIMPhaseDiagram.Classical.S15

namespace TFIMPhaseDiagram.Classical.S15P
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15

/-- semantics of one instruction -/
def stepI : RAMInstruction → Tape → ℕ → State → State
  | .core (.rconst i c), _, _, s => ⟨s.pc + 1, Function.update s.R i c, s.N⟩
  | .core (.radd i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j + s.R k), s.N⟩
  | .core (.rsub i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j - s.R k), s.N⟩
  | .core (.rmul i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j * s.R k), s.N⟩
  | .core (.rdiv i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j / s.R k), s.N⟩
  | .core (.rsqrt i j), _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.sqrt (s.R j)), s.N⟩
  | .core (.rload i j), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R (s.N j)), s.N⟩
  | .core (.rstore i j), _, _, s => ⟨s.pc + 1, Function.update s.R (s.N i) (s.R j), s.N⟩
  | .core (.nconst i m), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i m⟩
  | .core (.nadd i j k), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N j + s.N k)⟩
  | .core (.nsub i j k), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N j - s.N k)⟩
  | .core (.nload i j), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N (s.N j))⟩
  | .core (.nstore i j), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N (s.N i) (s.N j)⟩
  | .core (.rblt i j l), _, _, s => if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩
  | .core (.nblt i j l), _, _, s => if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩
  | .core (.gauss i), ω, t, s => ⟨s.pc + 1, Function.update s.R i (ω t).1, s.N⟩
  | .core (.unif i), ω, t, s => ⟨s.pc + 1, Function.update s.R i (ω t).2, s.N⟩
  | .core .halt, _, _, s => s
  | .exp i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.exp (s.R j)), s.N⟩
  | .log i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.log (s.R j)), s.N⟩
  | .truncate i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Int.floor (s.R j)), s.N⟩
  | .toIndex i j, _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (Nat.floor (s.R j))⟩
  | .fromIndex i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (s.N j), s.N⟩

lemma core_get (P : RAMProgram) (n : ℕ) (i : Instr) (h : P[n]? = some (.core i)) :
    (coreProjection P)[n]? = some i := by
  unfold coreProjection
  rw [List.getElem?_map, h]
  rfl

lemma ramStep_eq (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (ins : RAMInstruction)
    (h : P[s.pc]? = some ins) : ramStep P ω t s = stepI ins ω t s := by
  cases ins with
  | core i =>
    have hc := core_get P s.pc i h
    unfold ramStep
    rw [h]
    simp only
    unfold MatMulTimeLP.step
    rw [hc]
    cases i <;> rfl
  | exp i j => unfold ramStep; rw [h]; rfl
  | log i j => unfold ramStep; rw [h]; rfl
  | truncate i j => unfold ramStep; rw [h]; rfl
  | toIndex i j => unfold ramStep; rw [h]; rfl
  | fromIndex i j => unfold ramStep; rw [h]; rfl

/-- running `n` steps from time `t` -/
def exec (P : RAMProgram) (ω : Tape) : ℕ → State → ℕ → State
  | _, s, 0 => s
  | t, s, n + 1 => exec P ω (t + 1) (ramStep P ω t s) n

lemma exec_zero (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) : exec P ω t s 0 = s := rfl
lemma exec_succ (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (n : ℕ) :
    exec P ω t s (n + 1) = exec P ω (t + 1) (ramStep P ω t s) n := rfl

lemma exec_add (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (m n : ℕ) :
    exec P ω t s (m + n) = exec P ω (t + m) (exec P ω t s m) n := by
  induction m generalizing t s with
  | zero => simp [exec_zero]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, exec_succ, ih, exec_succ]
    congr 1; omega

lemma ramState_add (P : RAMProgram) (input : List ℝ) (ω : Tape) (t n : ℕ) :
    ramState P input ω (t + n) = exec P ω t (ramState P input ω t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, ramState, ih, show n + 1 = n + 1 from rfl, exec_add, exec_succ, exec_zero]

/-- straight-line instructions: no jumps, no halt -/
def straight : RAMInstruction → Prop
  | .core (.rblt _ _ _) => False
  | .core (.nblt _ _ _) => False
  | .core .halt => False
  | _ => True

lemma stepI_pc (ins : RAMInstruction) (h : straight ins) (ω : Tape) (t : ℕ) (s : State) :
    (stepI ins ω t s).pc = s.pc + 1 := by
  cases ins with
  | core i => cases i <;> simp_all [stepI, straight]
  | _ => rfl

/-- running a list of instructions -/
def runList : List RAMInstruction → Tape → ℕ → State → State
  | [], _, _, s => s
  | i :: is, ω, t, s => runList is ω (t + 1) (stepI i ω t s)

lemma exec_block (P : RAMProgram) (ω : Tape) (a : ℕ) (is : List RAMInstruction)
    (hsub : (P.drop a).take is.length = is) (hstr : ∀ ins ∈ is, straight ins)
    (t : ℕ) (s : State) (hs : s.pc = a) :
    exec P ω t s is.length = runList is ω t s := by
  induction is generalizing a t s with
  | nil => rfl
  | cons i is ih =>
    have hP : P[a]? = some i := by
      have := congrArg (fun l => l[0]?) hsub
      simp only [List.getElem?_cons_zero] at this
      rw [List.getElem?_take, if_pos (by simp), List.getElem?_drop, Nat.add_zero] at this
      exact this
    rw [List.length_cons, exec_succ, runList, ramStep_eq P ω t s i (hs ▸ hP)]
    apply ih (a + 1)
    · rw [List.length_cons] at hsub
      have key : ∀ (l : List RAMInstruction) (n : ℕ), l.take (n + 1) = i :: is → (l.drop 1).take n = is := by
        intro l n hl
        cases l with
        | nil => simp at hl
        | cons x xs => simp only [List.take_succ_cons, List.cons.injEq] at hl; simpa using hl.2
      have := key _ _ hsub
      rwa [List.drop_drop, show a + 1 = a + 1 from rfl] at this
    · exact fun ins hins => hstr ins (List.mem_cons_of_mem _ hins)
    · rw [stepI_pc i (hstr i List.mem_cons_self), hs]

lemma exec_block' (P : RAMProgram) (ω : Tape) (A is B : List RAMInstruction) (hP : P = A ++ (is ++ B))
    (hstr : ∀ ins ∈ is, straight ins) (t : ℕ) (s : State) (hs : s.pc = A.length) :
    exec P ω t s is.length = runList is ω t s := by
  apply exec_block P ω A.length is _ hstr t s hs
  rw [hP, List.drop_left, List.take_left']; rfl

lemma get_split (P : RAMProgram) (A is B : List RAMInstruction) (hP : P = A ++ (is ++ B)) (j : ℕ)
    (hj : j < is.length) : P[A.length + j]? = is[j]? := by
  rw [hP, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-- one-instruction block lookup -/
lemma get_single (P : RAMProgram) (A B : List RAMInstruction) (i : RAMInstruction) (hP : P = A ++ ([i] ++ B)) :
    P[A.length]? = some i := by
  have := get_split P A [i] B hP 0 (by simp)
  simpa using this

/-- an unconditional jump `nblt 3 2 l` with `N 3 = 0`, `N 2 = 1` -/
lemma step_jmp (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (l : ℕ)
    (h : P[s.pc]? = some (.core (.nblt 3 2 l))) (h3 : s.N 3 = 0) (h2 : s.N 2 = 1) :
    ramStep P ω t s = ⟨l, s.R, s.N⟩ := by
  rw [ramStep_eq P ω t s _ h]
  simp [stepI, h3, h2]

lemma step_nblt (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (i j l : ℕ)
    (h : P[s.pc]? = some (.core (.nblt i j l))) :
    ramStep P ω t s = if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩ := by
  rw [ramStep_eq P ω t s _ h]; rfl

lemma step_rblt (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (i j l : ℕ)
    (h : P[s.pc]? = some (.core (.rblt i j l))) :
    ramStep P ω t s = if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩ := by
  rw [ramStep_eq P ω t s _ h]; rfl

/-- generic counted loop: head `nblt c lim (h+2)`, `nblt 3 2 ex`, straight body, `nblt 3 2 h` -/
def loopIter (body : List RAMInstruction) (ω : Tape) (h : ℕ) : ℕ → ℕ → State → State
  | 0, _, s => s
  | i + 1, t, s => loopIter body ω h i (t + body.length + 2)
      (let s' := runList body ω (t + 1) ⟨h + 2, s.R, s.N⟩; ⟨h, s'.R, s'.N⟩)

lemma exec_one (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) : exec P ω t s 1 = ramStep P ω t s := rfl

lemma runList_pc (ω : Tape) : ∀ (bl : List RAMInstruction) (tt : ℕ) (ss : State), (∀ ins ∈ bl, straight ins) →
    (runList bl ω tt ss).pc = ss.pc + bl.length := by
  intro bl
  induction bl with
  | nil => intro tt ss _; simp [runList]
  | cons i bl ihb =>
    intro tt ss hb
    simp only [runList, List.length_cons]
    rw [ihb (tt + 1) _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)), stepI_pc i (hb i List.mem_cons_self)]
    omega

lemma loop_run (P : RAMProgram) (ω : Tape) (h ex c lim : ℕ) (body : List RAMInstruction)
    (hhead : P[h]? = some (.core (.nblt c lim (h + 2))))
    (hjmp : P[h + 1]? = some (.core (.nblt 3 2 ex)))
    (hbody : (P.drop (h + 2)).take body.length = body) (hstr : ∀ ins ∈ body, straight ins)
    (hback : P[h + 2 + body.length]? = some (.core (.nblt 3 2 h))) :
    ∀ (n t : ℕ) (s : State), s.pc = h →
      (∀ i ≤ n, (loopIter body ω h i t s).N 3 = 0 ∧ (loopIter body ω h i t s).N 2 = 1) →
      (∀ i < n, (loopIter body ω h i t s).N c < (loopIter body ω h i t s).N lim) →
      ¬ ((loopIter body ω h n t s).N c < (loopIter body ω h n t s).N lim) →
      exec P ω t s (n * (body.length + 2) + 2) =
        ⟨ex, (loopIter body ω h n t s).R, (loopIter body ω h n t s).N⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hs hconst _ hstop
    simp only [loopIter] at hstop hconst ⊢
    have h0 := hconst 0 le_rfl
    simp only [loopIter] at h0
    rw [zero_mul, zero_add, show (2:ℕ) = 1 + 1 from rfl, exec_add, exec_one, exec_one,
      step_nblt P ω t s c lim (h+2) (hs ▸ hhead), if_neg hstop]
    exact step_jmp P ω (t+1) _ ex (by show P[s.pc + 1]? = _; rw [hs]; exact hjmp) h0.1 h0.2
  | succ n ih =>
    intro t s hs hconst hgo hstop
    have hgo0 := hgo 0 (Nat.succ_pos n)
    simp only [loopIter] at hgo0
    set s1 : State := ⟨h + 2, s.R, s.N⟩ with hs1
    set s2 := runList body ω (t + 1) s1 with hs2
    have hpc2 : s2.pc = h + 2 + body.length := by
      rw [hs2, runList_pc ω body (t+1) s1 hstr]
    have hc1 := hconst 1 (by omega)
    simp only [loopIter] at hc1
    have hiter : exec P ω t s (body.length + 2) = ⟨h, s2.R, s2.N⟩ := by
      rw [show body.length + 2 = 1 + (body.length + 1) by omega, exec_add, exec_one,
        step_nblt P ω t s c lim (h+2) (hs ▸ hhead), if_pos hgo0, exec_add,
        exec_block P ω (h + 2) body hbody hstr (t+1) s1 rfl, exec_one]
      exact step_jmp P ω _ s2 h (by rw [hpc2]; exact hback) hc1.1 hc1.2
    rw [show (n + 1) * (body.length + 2) + 2 = (body.length + 2) + (n * (body.length + 2) + 2) by ring,
      exec_add, hiter]
    have := ih (t + (body.length + 2)) ⟨h, s2.R, s2.N⟩ rfl
      (fun i hi => by have := hconst (i+1) (by omega); simpa only [loopIter, Nat.add_assoc] using this)
      (fun i hi => by have := hgo (i+1) (by omega); simpa only [loopIter, Nat.add_assoc] using this)
      (by simpa only [loopIter, Nat.add_assoc] using hstop)
    rw [this]
    rfl

set_option maxRecDepth 8000
-- generated by gen/prog15.py
def b_hdr0 : RAMProgram := [.toIndex 0 0,
  .toIndex 1 1,
  .core (.nconst 2 1),
  .core (.nconst 13 9),
  .core (.nconst 16 2),
  .core (.nconst 17 3),
  .core (.nconst 18 4),
  .core (.nconst 19 5),
  .core (.nconst 20 6),
  .core (.nconst 21 7),
  .core (.nconst 22 8)]
def b_hdr1 : RAMProgram := [.core (.nblt 1 2 16)]
def b_hdrPar0 : RAMProgram := [.core (.nadd 4 0 0),
  .core (.nadd 4 4 18),
  .core (.nconst 7 4)]
def b_hdrPar1 : RAMProgram := [.core (.nblt 3 2 20)]
def b_hdrOrd0 : RAMProgram := [.core (.nadd 4 0 0),
  .core (.nadd 4 4 0),
  .core (.nadd 4 4 16),
  .core (.nadd 7 0 16)]
def b_hdrCommon0 : RAMProgram := [.core (.nadd 5 4 0),
  .core (.nadd 6 5 4),
  .core (.nadd 14 0 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 13),
  .core (.nadd 14 14 6),
  .core (.nconst 8 0)]
def b_copyHead0 : RAMProgram := [.core (.nblt 8 4 35)]
def b_copyHead1 : RAMProgram := [.core (.nblt 3 2 40)]
def b_copyBody0 : RAMProgram := [.core (.rload 0 8),
  .core (.nadd 9 5 8),
  .core (.rstore 9 0),
  .core (.nadd 8 8 2)]
def b_copyJmp0 : RAMProgram := [.core (.nblt 3 2 33)]
def b_caseTest0 : RAMProgram := [.core (.nblt 1 2 95)]
def b_parLoad0 : RAMProgram := [.core (.nadd 9 5 16),
  .core (.rload 1 9),
  .core (.nadd 9 5 17),
  .core (.rload 2 9),
  .core (.rconst 0 0)]
def b_parTest0 : RAMProgram := [.core (.rblt 0 1 64)]
def b_szero0 : RAMProgram := [.core (.nadd 9 14 2),
  .core (.rstore 9 2),
  .core (.rconst 0 0),
  .core (.nadd 9 14 16),
  .core (.rstore 9 0),
  .core (.nadd 9 14 17),
  .core (.rstore 9 0),
  .core (.nadd 9 14 19),
  .core (.rstore 9 0),
  .core (.rconst 0 1),
  .core (.nadd 9 14 18),
  .core (.rstore 9 0),
  .core (.nadd 9 14 20),
  .core (.rstore 9 2),
  .core (.nadd 11 14 3),
  .core (.nconst 12 0)]
def b_szeroJmp0 : RAMProgram := [.core (.nblt 3 2 111)]
def b_spos0 : RAMProgram := [.fromIndex 3 0,
  .core (.rdiv 4 1 3),
  .exp 5 4,
  .core (.rconst 0 0),
  .core (.rsub 6 0 4),
  .exp 6 6,
  .core (.radd 7 5 6),
  .core (.rsub 8 5 6),
  .core (.rdiv 7 7 8),
  .log 7 7,
  .core (.rconst 0 2),
  .core (.rdiv 7 7 0),
  .core (.nadd 9 14 3),
  .core (.rstore 9 7),
  .core (.rconst 0 0),
  .core (.nadd 9 14 2),
  .core (.rstore 9 0),
  .core (.nadd 9 14 18),
  .core (.rstore 9 0),
  .core (.nadd 9 14 20),
  .core (.rstore 9 0),
  .core (.nadd 9 14 16),
  .core (.rstore 9 2),
  .core (.rconst 0 1),
  .core (.nadd 9 14 17),
  .core (.rstore 9 0),
  .core (.nadd 9 14 19),
  .core (.rstore 9 0),
  .core (.nadd 11 14 3),
  .core (.nconst 12 0)]
def b_sposJmp0 : RAMProgram := [.core (.nblt 3 2 111)]
def b_sord0 : RAMProgram := [.core (.rconst 0 0),
  .core (.nadd 9 14 2),
  .core (.rstore 9 0),
  .core (.nadd 9 14 16),
  .core (.rstore 9 0),
  .core (.nadd 9 14 18),
  .core (.rstore 9 0),
  .core (.nadd 9 14 20),
  .core (.rstore 9 0),
  .core (.rconst 0 1),
  .core (.nadd 9 14 17),
  .core (.rstore 9 0),
  .core (.nadd 9 14 19),
  .core (.rstore 9 0),
  .core (.nadd 11 5 16),
  .core (.nconst 12 1)]
def b_setupPre0 : RAMProgram := [.core (.nadd 9 14 17),
  .core (.rload 1 9),
  .core (.nadd 9 14 18),
  .core (.rload 2 9),
  .core (.nadd 9 14 19),
  .core (.rload 3 9),
  .core (.nadd 9 14 20),
  .core (.rload 4 9),
  .core (.nadd 7 5 7),
  .core (.nadd 10 6 3),
  .core (.nconst 8 0)]
def b_setupHead0 : RAMProgram := [.core (.nblt 8 0 124)]
def b_setupHead1 : RAMProgram := [.core (.nblt 3 2 169)]
def b_setupBody0 : RAMProgram := [.core (.rload 5 7),
  .core (.nadd 9 7 2),
  .core (.rload 6 9),
  .core (.rmul 7 5 5),
  .core (.rconst 0 1),
  .core (.rsub 7 0 7),
  .exp 8 6,
  .core (.rmul 8 7 8),
  .core (.radd 9 5 0),
  .core (.rmul 9 5 9),
  .core (.rconst 0 2),
  .core (.rdiv 9 9 0),
  .core (.radd 8 8 9),
  .core (.nadd 9 10 3),
  .core (.rstore 9 8),
  .core (.rconst 0 0),
  .core (.rsub 8 0 6),
  .exp 8 8,
  .core (.rmul 8 7 8),
  .core (.rconst 0 1),
  .core (.rsub 9 5 0),
  .core (.rmul 9 5 9),
  .core (.rconst 0 2),
  .core (.rdiv 9 9 0),
  .core (.radd 8 8 9),
  .core (.nadd 9 10 2),
  .core (.rstore 9 8),
  .core (.rload 5 11),
  .exp 6 5,
  .core (.rmul 6 1 6),
  .core (.radd 6 6 2),
  .core (.nadd 9 10 16),
  .core (.rstore 9 6),
  .core (.rconst 0 0),
  .core (.rsub 6 0 5),
  .exp 6 6,
  .core (.rmul 6 3 6),
  .core (.radd 6 6 4),
  .core (.nadd 9 10 17),
  .core (.rstore 9 6),
  .core (.nadd 10 10 13),
  .core (.nadd 7 7 16),
  .core (.nadd 11 11 12),
  .core (.nadd 8 8 2)]
def b_setupJmp0 : RAMProgram := [.core (.nblt 3 2 122)]
def b_fixup0 : RAMProgram := [.core (.nsub 23 10 13),
  .core (.nadd 9 14 16),
  .core (.rload 1 9),
  .core (.nadd 9 14 2),
  .core (.rload 2 9),
  .core (.nadd 9 23 16),
  .core (.rload 3 9),
  .core (.nadd 9 23 17),
  .core (.rload 4 9),
  .core (.rconst 0 1),
  .core (.rsub 5 0 1),
  .core (.rmul 6 5 3),
  .core (.rmul 7 1 4),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 16),
  .core (.rstore 9 6),
  .core (.rmul 6 5 4),
  .core (.rmul 7 1 3),
  .core (.radd 6 6 7),
  .core (.rsub 8 0 2),
  .core (.rmul 6 6 8),
  .core (.nadd 9 23 17),
  .core (.rstore 9 6),
  .core (.nadd 9 10 18),
  .core (.rstore 9 0),
  .core (.nadd 9 10 21),
  .core (.rstore 9 0),
  .core (.nadd 9 10 19),
  .core (.rstore 9 2),
  .core (.nadd 9 10 20),
  .core (.rstore 9 2),
  .core (.rsub 2 0 2),
  .core (.nadd 9 14 2),
  .core (.rload 1 9),
  .core (.nconst 8 0)]
def b_backHead0 : RAMProgram := [.core (.nblt 8 0 206)]
def b_backHead1 : RAMProgram := [.core (.nblt 3 2 274)]
def b_backBody0 : RAMProgram := [.core (.nsub 23 10 13),
  .core (.nadd 9 23 16),
  .core (.rload 3 9),
  .core (.nadd 9 23 17),
  .core (.rload 4 9),
  .core (.nadd 9 10 19),
  .core (.rload 6 9),
  .core (.rmul 6 2 6),
  .core (.nadd 9 10 21),
  .core (.rload 7 9),
  .core (.rmul 7 1 7),
  .core (.radd 6 6 7),
  .core (.rmul 6 4 6),
  .core (.nadd 9 10 18),
  .core (.rload 7 9),
  .core (.rmul 7 3 7),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 3),
  .core (.rload 5 9),
  .core (.rmul 6 5 6),
  .core (.nadd 9 23 18),
  .core (.rstore 9 6),
  .core (.nadd 9 10 18),
  .core (.rload 6 9),
  .core (.rmul 6 2 6),
  .core (.nadd 9 10 20),
  .core (.rload 7 9),
  .core (.rmul 7 1 7),
  .core (.radd 6 6 7),
  .core (.rmul 6 4 6),
  .core (.nadd 9 10 19),
  .core (.rload 7 9),
  .core (.rmul 7 3 7),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 2),
  .core (.rload 5 9),
  .core (.rmul 6 5 6),
  .core (.nadd 9 23 19),
  .core (.rstore 9 6),
  .core (.nadd 9 10 21),
  .core (.rload 6 9),
  .core (.rmul 6 2 6),
  .core (.rmul 6 4 6),
  .core (.nadd 9 10 20),
  .core (.rload 7 9),
  .core (.rmul 7 3 7),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 3),
  .core (.rload 5 9),
  .core (.rmul 6 5 6),
  .core (.nadd 9 23 20),
  .core (.rstore 9 6),
  .core (.nadd 9 10 20),
  .core (.rload 6 9),
  .core (.rmul 6 2 6),
  .core (.rmul 6 4 6),
  .core (.nadd 9 10 21),
  .core (.rload 7 9),
  .core (.rmul 7 3 7),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 2),
  .core (.rload 5 9),
  .core (.rmul 6 5 6),
  .core (.nadd 9 23 21),
  .core (.rstore 9 6),
  .core (.nsub 10 10 13),
  .core (.nadd 8 8 2)]
def b_backJmp0 : RAMProgram := [.core (.nblt 3 2 204)]
def b_fwd00 : RAMProgram := [.core (.nadd 9 10 21),
  .core (.rload 3 9),
  .core (.rmul 3 2 3),
  .core (.nadd 9 10 19),
  .core (.rload 4 9),
  .core (.rmul 4 1 4),
  .core (.radd 3 3 4),
  .core (.nadd 9 10 18),
  .core (.rload 4 9),
  .core (.radd 4 3 4),
  .core (.rdiv 5 3 4),
  .core (.unif 6),
  .core (.rsub 7 6 5),
  .core (.nadd 9 10 22),
  .core (.rstore 9 7),
  .core (.rmul 6 7 7),
  .core (.rconst 0 1),
  .core (.radd 6 6 0),
  .core (.rdiv 6 7 6),
  .truncate 6 6,
  .core (.rconst 0 0),
  .core (.rsub 6 0 6),
  .core (.rmul 9 2 6),
  .core (.radd 8 6 0),
  .core (.nconst 8 1)]
def b_fwdHead0 : RAMProgram := [.core (.nblt 8 0 301)]
def b_fwdHead1 : RAMProgram := [.core (.nblt 3 2 389)]
def b_fwdBody0 : RAMProgram := [.core (.nadd 23 10 13),
  .core (.rconst 0 1),
  .core (.rsub 3 0 8),
  .core (.nadd 9 10 3),
  .core (.rload 5 9),
  .core (.rmul 5 3 5),
  .core (.nadd 9 10 2),
  .core (.rload 6 9),
  .core (.rmul 6 8 6),
  .core (.radd 4 5 6),
  .core (.nadd 9 10 16),
  .core (.rload 5 9),
  .core (.rmul 5 8 5),
  .core (.nadd 9 10 17),
  .core (.rload 6 9),
  .core (.rmul 6 3 6),
  .core (.radd 5 5 6),
  .core (.rmul 6 1 9),
  .core (.rmul 6 6 3),
  .core (.rconst 0 1),
  .core (.rsub 6 0 6),
  .core (.rmul 5 5 6),
  .core (.rmul 5 4 5),
  .core (.rsub 6 0 9),
  .core (.rmul 6 3 6),
  .core (.rmul 6 1 6),
  .core (.radd 6 9 6),
  .core (.nadd 9 23 19),
  .core (.rload 7 9),
  .core (.rconst 0 1),
  .core (.rsub 0 0 6),
  .core (.rmul 7 0 7),
  .core (.nadd 9 23 21),
  .core (.rload 0 9),
  .core (.rmul 0 6 0),
  .core (.radd 7 7 0),
  .core (.rmul 5 5 7),
  .core (.nadd 9 10 16),
  .core (.rload 6 9),
  .core (.rmul 6 3 6),
  .core (.nadd 9 10 17),
  .core (.rload 7 9),
  .core (.rmul 7 8 7),
  .core (.radd 6 6 7),
  .core (.rmul 7 1 9),
  .core (.rmul 7 7 8),
  .core (.rconst 0 1),
  .core (.rsub 7 0 7),
  .core (.rmul 6 6 7),
  .core (.rmul 6 4 6),
  .core (.rsub 7 0 9),
  .core (.rmul 7 8 7),
  .core (.rmul 7 1 7),
  .core (.radd 7 9 7),
  .core (.rsub 4 0 7),
  .core (.nadd 9 23 18),
  .core (.rload 0 9),
  .core (.rmul 4 4 0),
  .core (.nadd 9 23 20),
  .core (.rload 0 9),
  .core (.rmul 0 7 0),
  .core (.radd 4 4 0),
  .core (.rmul 6 6 4),
  .core (.radd 6 5 6),
  .core (.rdiv 5 5 6),
  .core (.unif 6),
  .core (.rsub 7 6 5),
  .core (.nadd 9 23 22),
  .core (.rstore 9 7),
  .core (.rmul 6 7 7),
  .core (.rconst 0 1),
  .core (.radd 6 6 0),
  .core (.rdiv 6 7 6),
  .truncate 6 6,
  .core (.rconst 0 0),
  .core (.rsub 6 0 6),
  .core (.rsub 7 8 6),
  .core (.rmul 7 7 7),
  .core (.rmul 7 1 7),
  .core (.rconst 0 1),
  .core (.rsub 4 0 9),
  .core (.rmul 7 7 4),
  .core (.radd 9 9 7),
  .core (.rconst 0 0),
  .core (.radd 8 6 0),
  .core (.nadd 10 10 13),
  .core (.nadd 8 8 2)]
def b_fwdJmp0 : RAMProgram := [.core (.nblt 3 2 299)]
def b_outPre0 : RAMProgram := [.core (.nconst 8 0),
  .core (.nadd 10 6 22),
  .core (.nadd 23 4 3)]
def b_outHead0 : RAMProgram := [.core (.nblt 8 0 394)]
def b_outHead1 : RAMProgram := [.core (.nblt 3 2 400)]
def b_outBody0 : RAMProgram := [.core (.rload 0 10),
  .core (.rstore 23 0),
  .core (.nadd 10 10 13),
  .core (.nadd 23 23 2),
  .core (.nadd 8 8 2)]
def b_outJmp0 : RAMProgram := [.core (.nblt 3 2 392)]
def b_fin0 : RAMProgram := [.core .halt]
def prog : RAMProgram := b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0
lemma len_hdr0 : b_hdr0.length = 11 := rfl
lemma len_hdr1 : b_hdr1.length = 1 := rfl
lemma len_hdrPar0 : b_hdrPar0.length = 3 := rfl
lemma len_hdrPar1 : b_hdrPar1.length = 1 := rfl
lemma len_hdrOrd0 : b_hdrOrd0.length = 4 := rfl
lemma len_hdrCommon0 : b_hdrCommon0.length = 13 := rfl
lemma len_copyHead0 : b_copyHead0.length = 1 := rfl
lemma len_copyHead1 : b_copyHead1.length = 1 := rfl
lemma len_copyBody0 : b_copyBody0.length = 4 := rfl
lemma len_copyJmp0 : b_copyJmp0.length = 1 := rfl
lemma len_caseTest0 : b_caseTest0.length = 1 := rfl
lemma len_parLoad0 : b_parLoad0.length = 5 := rfl
lemma len_parTest0 : b_parTest0.length = 1 := rfl
lemma len_szero0 : b_szero0.length = 16 := rfl
lemma len_szeroJmp0 : b_szeroJmp0.length = 1 := rfl
lemma len_spos0 : b_spos0.length = 30 := rfl
lemma len_sposJmp0 : b_sposJmp0.length = 1 := rfl
lemma len_sord0 : b_sord0.length = 16 := rfl
lemma len_setupPre0 : b_setupPre0.length = 11 := rfl
lemma len_setupHead0 : b_setupHead0.length = 1 := rfl
lemma len_setupHead1 : b_setupHead1.length = 1 := rfl
lemma len_setupBody0 : b_setupBody0.length = 44 := rfl
lemma len_setupJmp0 : b_setupJmp0.length = 1 := rfl
lemma len_fixup0 : b_fixup0.length = 35 := rfl
lemma len_backHead0 : b_backHead0.length = 1 := rfl
lemma len_backHead1 : b_backHead1.length = 1 := rfl
lemma len_backBody0 : b_backBody0.length = 67 := rfl
lemma len_backJmp0 : b_backJmp0.length = 1 := rfl
lemma len_fwd00 : b_fwd00.length = 25 := rfl
lemma len_fwdHead0 : b_fwdHead0.length = 1 := rfl
lemma len_fwdHead1 : b_fwdHead1.length = 1 := rfl
lemma len_fwdBody0 : b_fwdBody0.length = 87 := rfl
lemma len_fwdJmp0 : b_fwdJmp0.length = 1 := rfl
lemma len_outPre0 : b_outPre0.length = 3 := rfl
lemma len_outHead0 : b_outHead0.length = 1 := rfl
lemma len_outHead1 : b_outHead1.length = 1 := rfl
lemma len_outBody0 : b_outBody0.length = 5 := rfl
lemma len_outJmp0 : b_outJmp0.length = 1 := rfl
lemma len_fin0 : b_fin0.length = 1 := rfl
lemma split_hdr0 : prog = ([]) ++ (b_hdr0 ++ (b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_hdr0 : ([] : RAMProgram).length = 0 := rfl
lemma split_hdr1 : prog = (b_hdr0) ++ (b_hdr1 ++ (b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_hdr1 : (b_hdr0).length = 11 := by
  simp only [List.length_append, len_hdr0]
lemma split_hdrPar0 : prog = (b_hdr0 ++ b_hdr1) ++ (b_hdrPar0 ++ (b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_hdrPar0 : (b_hdr0 ++ b_hdr1).length = 12 := by
  simp only [List.length_append, len_hdr0, len_hdr1]
lemma split_hdrPar1 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0) ++ (b_hdrPar1 ++ (b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_hdrPar1 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0).length = 15 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0]
lemma split_hdrOrd0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1) ++ (b_hdrOrd0 ++ (b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_hdrOrd0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1).length = 16 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1]
lemma split_hdrCommon0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0) ++ (b_hdrCommon0 ++ (b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_hdrCommon0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0).length = 20 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0]
lemma split_copyHead0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0) ++ (b_copyHead0 ++ (b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_copyHead0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0).length = 33 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0]
lemma split_copyHead1 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0) ++ (b_copyHead1 ++ (b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_copyHead1 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0).length = 34 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0]
lemma split_copyBody0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1) ++ (b_copyBody0 ++ (b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_copyBody0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1).length = 35 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1]
lemma split_copyJmp0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0) ++ (b_copyJmp0 ++ (b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_copyJmp0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0).length = 39 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0]
lemma split_caseTest0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0) ++ (b_caseTest0 ++ (b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_caseTest0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0).length = 40 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0]
lemma split_parLoad0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0) ++ (b_parLoad0 ++ (b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_parLoad0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0).length = 41 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0]
lemma split_parTest0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0) ++ (b_parTest0 ++ (b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_parTest0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0).length = 46 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0]
lemma split_szero0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0) ++ (b_szero0 ++ (b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_szero0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0).length = 47 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0]
lemma split_szeroJmp0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0) ++ (b_szeroJmp0 ++ (b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_szeroJmp0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0).length = 63 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0]
lemma split_spos0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0) ++ (b_spos0 ++ (b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_spos0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0).length = 64 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0]
lemma split_sposJmp0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0) ++ (b_sposJmp0 ++ (b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_sposJmp0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0).length = 94 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0]
lemma split_sord0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0) ++ (b_sord0 ++ (b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_sord0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0).length = 95 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0]
lemma split_setupPre0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0) ++ (b_setupPre0 ++ (b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_setupPre0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0).length = 111 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0]
lemma split_setupHead0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0) ++ (b_setupHead0 ++ (b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_setupHead0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0).length = 122 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0]
lemma split_setupHead1 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0) ++ (b_setupHead1 ++ (b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_setupHead1 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0).length = 123 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0]
lemma split_setupBody0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1) ++ (b_setupBody0 ++ (b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_setupBody0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1).length = 124 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1]
lemma split_setupJmp0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0) ++ (b_setupJmp0 ++ (b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_setupJmp0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0).length = 168 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0]
lemma split_fixup0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0) ++ (b_fixup0 ++ (b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_fixup0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0).length = 169 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0]
lemma split_backHead0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0) ++ (b_backHead0 ++ (b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_backHead0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0).length = 204 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0]
lemma split_backHead1 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0) ++ (b_backHead1 ++ (b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_backHead1 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0).length = 205 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0]
lemma split_backBody0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1) ++ (b_backBody0 ++ (b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_backBody0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1).length = 206 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1]
lemma split_backJmp0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0) ++ (b_backJmp0 ++ (b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_backJmp0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0).length = 273 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0]
lemma split_fwd00 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0) ++ (b_fwd00 ++ (b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_fwd00 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0).length = 274 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0]
lemma split_fwdHead0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00) ++ (b_fwdHead0 ++ (b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_fwdHead0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00).length = 299 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00]
lemma split_fwdHead1 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0) ++ (b_fwdHead1 ++ (b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_fwdHead1 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0).length = 300 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0]
lemma split_fwdBody0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1) ++ (b_fwdBody0 ++ (b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_fwdBody0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1).length = 301 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0, len_fwdHead1]
lemma split_fwdJmp0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0) ++ (b_fwdJmp0 ++ (b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_fwdJmp0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0).length = 388 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0, len_fwdHead1, len_fwdBody0]
lemma split_outPre0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0) ++ (b_outPre0 ++ (b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_outPre0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0).length = 389 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0, len_fwdHead1, len_fwdBody0, len_fwdJmp0]
lemma split_outHead0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0) ++ (b_outHead0 ++ (b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_outHead0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0).length = 392 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0, len_fwdHead1, len_fwdBody0, len_fwdJmp0, len_outPre0]
lemma split_outHead1 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0) ++ (b_outHead1 ++ (b_outBody0 ++ b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_outHead1 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0).length = 393 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0, len_fwdHead1, len_fwdBody0, len_fwdJmp0, len_outPre0, len_outHead0]
lemma split_outBody0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1) ++ (b_outBody0 ++ (b_outJmp0 ++ b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_outBody0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1).length = 394 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0, len_fwdHead1, len_fwdBody0, len_fwdJmp0, len_outPre0, len_outHead0, len_outHead1]
lemma split_outJmp0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0) ++ (b_outJmp0 ++ (b_fin0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_outJmp0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0).length = 399 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0, len_fwdHead1, len_fwdBody0, len_fwdJmp0, len_outPre0, len_outHead0, len_outHead1, len_outBody0]
lemma split_fin0 : prog = (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0) ++ (b_fin0 ++ ([])) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_fin0 : (b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_copyHead0 ++ b_copyHead1 ++ b_copyBody0 ++ b_copyJmp0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0).length = 400 := by
  simp only [List.length_append, len_hdr0, len_hdr1, len_hdrPar0, len_hdrPar1, len_hdrOrd0, len_hdrCommon0, len_copyHead0, len_copyHead1, len_copyBody0, len_copyJmp0, len_caseTest0, len_parLoad0, len_parTest0, len_szero0, len_szeroJmp0, len_spos0, len_sposJmp0, len_sord0, len_setupPre0, len_setupHead0, len_setupHead1, len_setupBody0, len_setupJmp0, len_fixup0, len_backHead0, len_backHead1, len_backBody0, len_backJmp0, len_fwd00, len_fwdHead0, len_fwdHead1, len_fwdBody0, len_fwdJmp0, len_outPre0, len_outHead0, len_outHead1, len_outBody0, len_outJmp0]

section Input
variable {M : ℕ}

def ftag : Field → ℝ | .finite _ => 0 | .plus => 1 | .minus => -1
def fval : Field → ℝ | .finite a => a | _ => 0

lemma fieldCode_eq (f : Field) : fieldCode f = [ftag f, fval f] := by cases f <;> rfl

lemma flatMap_pair_len (n : ℕ) (a b : ℕ → ℝ) : ((List.range n).flatMap fun i => [a i, b i]).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; ring

lemma flatMap_pair_get (n : ℕ) (a b : ℕ → ℝ) (k : ℕ) (hk : k < n) :
    ((List.range n).flatMap fun i => [a i, b i])[2 * k]? = some (a k) ∧
    ((List.range n).flatMap fun i => [a i, b i])[2 * k + 1]? = some (b k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · have hl := flatMap_pair_len n a b
      rw [List.getElem?_append_left (by rw [hl]; omega), List.getElem?_append_left (by rw [hl]; omega)]
      exact ih hk
    · subst hk
      have hl := flatMap_pair_len k a b
      rw [List.getElem?_append_right (by rw [hl]), List.getElem?_append_right (by rw [hl]; omega), hl]
      simp

lemma flatMap_congr' {α β : Type} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

lemma finRange_flatMap (g : Fin M → List ℝ) :
    (List.finRange M).flatMap g = (List.range M).flatMap (fun i => if h : i < M then g ⟨i, h⟩ else []) := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1; funext i; simp [i.isLt]

def fieldsList (w : Fin M → Field) : List ℝ := (List.finRange M).flatMap (fun k => fieldCode (w k))

lemma fieldsList_eq (w : Fin M → Field) : fieldsList w = (List.range M).flatMap
    (fun i => [if h : i < M then ftag (w ⟨i, h⟩) else 0, if h : i < M then fval (w ⟨i, h⟩) else 0]) := by
  unfold fieldsList
  rw [finRange_flatMap]
  apply flatMap_congr'
  intro i hi
  rw [List.mem_range] at hi
  simp only [dif_pos hi, fieldCode_eq]

end Input

section Input2
variable {M : ℕ}

def Lof : CycleParameters M → ℕ
  | .ordinary _ => 3 * M + 2
  | .parity _ _ => 2 * M + 4
def F0of : CycleParameters M → ℕ
  | .ordinary _ => M + 2
  | .parity _ _ => 4
def tagOf : CycleParameters M → ℝ
  | .ordinary _ => 0
  | .parity _ _ => 1

lemma fieldsList_len (w : Fin M → Field) : (fieldsList w).length = 2 * M := by
  rw [fieldsList_eq, flatMap_pair_len]

lemma specCode_len (K : CycleParameters M) : (specCode K).length = F0of K - 1 := by
  cases K <;> simp [specCode, F0of, MatMulTimeLP.vecToList]

lemma cycleInput_eq (K : CycleParameters M) (w : Fin M → Field) :
    cycleInput K w = (M : ℝ) :: (specCode K ++ fieldsList w) := by
  simp [cycleInput, fieldsList]

lemma inp_len (K : CycleParameters M) (w : Fin M → Field) : (cycleInput K w).length = Lof K := by
  rw [cycleInput_eq, List.length_cons, List.length_append, fieldsList_len, specCode_len]
  cases K <;> simp [F0of, Lof] <;> omega

lemma getD_get (l : List ℝ) (i : ℕ) (x : ℝ) (h : l[i]? = some x) : l.getD i 0 = x := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

lemma inp_0 (K : CycleParameters M) (w : Fin M → Field) : (cycleInput K w).getD 0 0 = M := by
  rw [cycleInput_eq]; rfl

lemma inp_1 (K : CycleParameters M) (w : Fin M → Field) : (cycleInput K w).getD 1 0 = tagOf K := by
  rw [cycleInput_eq]; cases K <;> rfl

lemma inp_K (k : Fin M → ℝ) (w : Fin M → Field) (j : Fin M) :
    (cycleInput (.ordinary k) w).getD (2 + j.val) 0 = k j := by
  apply getD_get
  rw [cycleInput_eq, show 2 + j.val = (1 + j.val) + 1 by omega, List.getElem?_cons_succ]
  simp only [specCode, List.cons_append, List.singleton_append]
  rw [show 1 + j.val = j.val + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_left (by simp [MatMulTimeLP.vecToList])]
  simp [MatMulTimeLP.vecToList]

lemma inp_eta (η : ℝ) (p : Bool) (w : Fin M → Field) :
    (cycleInput (.parity η p) w).getD 2 0 = η ∧ (cycleInput (.parity η p) w).getD 3 0 = if p then 1 else 0 := by
  constructor <;> (apply getD_get; rw [cycleInput_eq]; rfl)

lemma inp_field (K : CycleParameters M) (w : Fin M → Field) (j : Fin M) :
    (cycleInput K w).getD (F0of K + 2 * j.val) 0 = ftag (w j) ∧
    (cycleInput K w).getD (F0of K + 2 * j.val + 1) 0 = fval (w j) := by
  have hF : 1 ≤ F0of K := by cases K <;> simp [F0of]
  have hs := specCode_len K
  have key := flatMap_pair_get M (fun i => if h : i < M then ftag (w ⟨i, h⟩) else 0)
    (fun i => if h : i < M then fval (w ⟨i, h⟩) else 0) j.val j.isLt
  simp only [dif_pos j.isLt] at key
  rw [← fieldsList_eq] at key
  constructor
  · apply getD_get
    rw [cycleInput_eq, show F0of K + 2 * j.val = (F0of K - 1 + 2 * j.val) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by rw [hs]; omega), hs,
      show F0of K - 1 + 2 * j.val - (F0of K - 1) = 2 * j.val by omega]
    exact key.1
  · apply getD_get
    rw [cycleInput_eq, show F0of K + 2 * j.val + 1 = (F0of K - 1 + 2 * j.val + 1) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by rw [hs]; omega), hs,
      show F0of K - 1 + 2 * j.val + 1 - (F0of K - 1) = 2 * j.val + 1 by omega]
    exact key.2

lemma inp_beyond (K : CycleParameters M) (w : Fin M → Field) (i : ℕ) (hi : Lof K ≤ i) :
    (cycleInput K w).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [inp_len]; exact hi)]; rfl

end Input2

lemma str_hdr0 : ∀ ins ∈ b_hdr0, straight ins := by
  simp only [b_hdr0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_hdr1 : prog[11]? = some (.core (.nblt 1 2 16)) := by
  have := get_single prog _ _ _ split_hdr1; rwa [prelen_hdr1] at this
lemma str_hdrPar0 : ∀ ins ∈ b_hdrPar0, straight ins := by
  simp only [b_hdrPar0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_hdrPar1 : prog[15]? = some (.core (.nblt 3 2 20)) := by
  have := get_single prog _ _ _ split_hdrPar1; rwa [prelen_hdrPar1] at this
lemma str_hdrOrd0 : ∀ ins ∈ b_hdrOrd0, straight ins := by
  simp only [b_hdrOrd0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma str_hdrCommon0 : ∀ ins ∈ b_hdrCommon0, straight ins := by
  simp only [b_hdrCommon0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_copyHead0 : prog[33]? = some (.core (.nblt 8 4 35)) := by
  have := get_single prog _ _ _ split_copyHead0; rwa [prelen_copyHead0] at this
lemma get_copyHead1 : prog[34]? = some (.core (.nblt 3 2 40)) := by
  have := get_single prog _ _ _ split_copyHead1; rwa [prelen_copyHead1] at this
lemma str_copyBody0 : ∀ ins ∈ b_copyBody0, straight ins := by
  simp only [b_copyBody0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_copyJmp0 : prog[39]? = some (.core (.nblt 3 2 33)) := by
  have := get_single prog _ _ _ split_copyJmp0; rwa [prelen_copyJmp0] at this
lemma get_caseTest0 : prog[40]? = some (.core (.nblt 1 2 95)) := by
  have := get_single prog _ _ _ split_caseTest0; rwa [prelen_caseTest0] at this
lemma str_parLoad0 : ∀ ins ∈ b_parLoad0, straight ins := by
  simp only [b_parLoad0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_parTest0 : prog[46]? = some (.core (.rblt 0 1 64)) := by
  have := get_single prog _ _ _ split_parTest0; rwa [prelen_parTest0] at this
lemma str_szero0 : ∀ ins ∈ b_szero0, straight ins := by
  simp only [b_szero0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_szeroJmp0 : prog[63]? = some (.core (.nblt 3 2 111)) := by
  have := get_single prog _ _ _ split_szeroJmp0; rwa [prelen_szeroJmp0] at this
lemma str_spos0 : ∀ ins ∈ b_spos0, straight ins := by
  simp only [b_spos0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_sposJmp0 : prog[94]? = some (.core (.nblt 3 2 111)) := by
  have := get_single prog _ _ _ split_sposJmp0; rwa [prelen_sposJmp0] at this
lemma str_sord0 : ∀ ins ∈ b_sord0, straight ins := by
  simp only [b_sord0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma str_setupPre0 : ∀ ins ∈ b_setupPre0, straight ins := by
  simp only [b_setupPre0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_setupHead0 : prog[122]? = some (.core (.nblt 8 0 124)) := by
  have := get_single prog _ _ _ split_setupHead0; rwa [prelen_setupHead0] at this
lemma get_setupHead1 : prog[123]? = some (.core (.nblt 3 2 169)) := by
  have := get_single prog _ _ _ split_setupHead1; rwa [prelen_setupHead1] at this
lemma str_setupBody0 : ∀ ins ∈ b_setupBody0, straight ins := by
  simp only [b_setupBody0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_setupJmp0 : prog[168]? = some (.core (.nblt 3 2 122)) := by
  have := get_single prog _ _ _ split_setupJmp0; rwa [prelen_setupJmp0] at this
lemma str_fixup0 : ∀ ins ∈ b_fixup0, straight ins := by
  simp only [b_fixup0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_backHead0 : prog[204]? = some (.core (.nblt 8 0 206)) := by
  have := get_single prog _ _ _ split_backHead0; rwa [prelen_backHead0] at this
lemma get_backHead1 : prog[205]? = some (.core (.nblt 3 2 274)) := by
  have := get_single prog _ _ _ split_backHead1; rwa [prelen_backHead1] at this
lemma str_backBody0 : ∀ ins ∈ b_backBody0, straight ins := by
  simp only [b_backBody0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_backJmp0 : prog[273]? = some (.core (.nblt 3 2 204)) := by
  have := get_single prog _ _ _ split_backJmp0; rwa [prelen_backJmp0] at this
lemma str_fwd00 : ∀ ins ∈ b_fwd00, straight ins := by
  simp only [b_fwd00, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_fwdHead0 : prog[299]? = some (.core (.nblt 8 0 301)) := by
  have := get_single prog _ _ _ split_fwdHead0; rwa [prelen_fwdHead0] at this
lemma get_fwdHead1 : prog[300]? = some (.core (.nblt 3 2 389)) := by
  have := get_single prog _ _ _ split_fwdHead1; rwa [prelen_fwdHead1] at this
lemma str_fwdBody0 : ∀ ins ∈ b_fwdBody0, straight ins := by
  simp only [b_fwdBody0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_fwdJmp0 : prog[388]? = some (.core (.nblt 3 2 299)) := by
  have := get_single prog _ _ _ split_fwdJmp0; rwa [prelen_fwdJmp0] at this
lemma str_outPre0 : ∀ ins ∈ b_outPre0, straight ins := by
  simp only [b_outPre0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_outHead0 : prog[392]? = some (.core (.nblt 8 0 394)) := by
  have := get_single prog _ _ _ split_outHead0; rwa [prelen_outHead0] at this
lemma get_outHead1 : prog[393]? = some (.core (.nblt 3 2 400)) := by
  have := get_single prog _ _ _ split_outHead1; rwa [prelen_outHead1] at this
lemma str_outBody0 : ∀ ins ∈ b_outBody0, straight ins := by
  simp only [b_outBody0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; simp [straight]
lemma get_outJmp0 : prog[399]? = some (.core (.nblt 3 2 392)) := by
  have := get_single prog _ _ _ split_outJmp0; rwa [prelen_outJmp0] at this
lemma get_fin0 : prog[400]? = some (.core .halt) := by
  have := get_single prog _ _ _ split_fin0; rwa [prelen_fin0] at this
section Phase1
variable {M : ℕ}

lemma run_blk (ω : Tape) (A is B : List RAMInstruction) (hP : prog = A ++ (is ++ B))
    (hstr : ∀ ins ∈ is, straight ins) (t : ℕ) (s : State) (n : ℕ) (hs : s.pc = A.length) :
    exec prog ω t s (is.length + n) = exec prog ω (t + is.length) (runList is ω t s) n := by
  rw [exec_add, exec_block' prog ω A is B hP hstr t s hs]

lemma run_blk' (ω : Tape) (A is B : List RAMInstruction) (hP : prog = A ++ (is ++ B))
    (hstr : ∀ ins ∈ is, straight ins) (m : ℕ) (hl : is.length = m) (t : ℕ) (s : State) (n : ℕ)
    (hs : s.pc = A.length) :
    exec prog ω t s (m + n) = exec prog ω (t + m) (runList is ω t s) n := by
  subst hl; exact run_blk ω A is B hP hstr t s n hs

def tagN : CycleParameters M → ℕ
  | .ordinary _ => 0
  | .parity _ _ => 1

/-- N-register facts after the header -/
structure HdrN (M : ℕ) (K : CycleParameters M) (N : ℕ → ℕ) : Prop where
  n0 : N 0 = M
  n1 : N 1 = tagN K
  n2 : N 2 = 1
  n3 : N 3 = 0
  n4 : N 4 = Lof K
  n5 : N 5 = Lof K + M
  n6 : N 6 = Lof K + M + Lof K
  n7 : N 7 = F0of K
  n13 : N 13 = 9
  n14 : N 14 = Lof K + M + Lof K + 9 * M + 9
  n16 : N 16 = 2
  n17 : N 17 = 3
  n18 : N 18 = 4
  n19 : N 19 = 5
  n20 : N 20 = 6
  n21 : N 21 = 7
  n22 : N 22 = 8

lemma phase1 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) :
    let s := ramState prog (cycleInput K w) ω 29
    s.pc = 33 ∧ s.R = (initState (cycleInput K w)).R ∧ s.N 8 = 0 ∧ HdrN M K s.N := by
  intro s
  have hR0 : (initState (cycleInput K w)).R 0 = M := inp_0 K w
  have hR1 : (initState (cycleInput K w)).R 1 = tagOf K := inp_1 K w
  have e : s = exec prog ω 0 (initState (cycleInput K w)) (11 + 18) := by
    show ramState prog (cycleInput K w) ω (0 + 29) = _
    rw [ramState_add]; rfl
  rw [run_blk' ω _ _ _ split_hdr0 str_hdr0 11 len_hdr0 0 _ 18 (by rw [prelen_hdr0]; rfl)] at e
  set s1 := runList b_hdr0 ω 0 (initState (cycleInput K w)) with hs1
  have hs1' : s1 = ⟨11, (initState (cycleInput K w)).R,
      Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
        (initState (cycleInput K w)).N 0 ⌊(initState (cycleInput K w)).R 0⌋₊) 1 ⌊(initState (cycleInput K w)).R 1⌋₊)
        2 1) 13 9) 16 2) 17 3) 18 4) 19 5) 20 6) 21 7) 22 8⟩ := by
    rw [hs1]; rfl
  rw [hR0, hR1] at hs1'
  have hfl0 : ⌊(M:ℝ)⌋₊ = M := Nat.floor_natCast M
  have hfl1 : ⌊tagOf K⌋₊ = tagN K := by cases K <;> simp [tagOf, tagN]
  rw [hfl0, hfl1] at hs1'
  cases K with
  | ordinary k =>
    have hlt : s1.N 1 < s1.N 2 := by rw [hs1']; simp [tagN]
    rw [show (18:ℕ) = 1 + 17 from rfl, exec_add, exec_one,
      step_nblt prog ω _ s1 1 2 16 (by rw [hs1']; exact get_hdr1), if_pos hlt] at e
    rw [run_blk' ω _ _ _ split_hdrOrd0 str_hdrOrd0 4 len_hdrOrd0 _ _ 13 (by rw [prelen_hdrOrd0])] at e
    rw [show (13:ℕ) = 13 + 0 from rfl, run_blk' ω _ _ _ split_hdrCommon0 str_hdrCommon0 13 len_hdrCommon0 _ _ 0
      (by rw [runList_pc ω _ _ _ str_hdrOrd0, len_hdrOrd0, prelen_hdrCommon0])] at e
    rw [exec_zero] at e
    rw [e, hs1']
    simp only [b_hdrOrd0, b_hdrCommon0, runList, stepI]
    refine ⟨?_, ?_, ?_, ?_⟩
    · trivial
    · trivial
    · simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; try rfl
    · constructor <;> simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false] <;>
        (try simp only [Lof, F0of, tagN]) <;> (first | omega | rfl)
  | parity η p =>
    have hlt : ¬ s1.N 1 < s1.N 2 := by rw [hs1']; simp [tagN]
    rw [show (18:ℕ) = 1 + 17 from rfl, exec_add, exec_one,
      step_nblt prog ω _ s1 1 2 16 (by rw [hs1']; exact get_hdr1), if_neg hlt] at e
    rw [show (17:ℕ) = 3 + 14 from rfl, run_blk' ω _ _ _ split_hdrPar0 str_hdrPar0 3 len_hdrPar0 _ _ 14
      (by rw [prelen_hdrPar0]; simp [hs1'])] at e
    rw [show (14:ℕ) = 1 + 13 from rfl, exec_add, exec_one] at e
    rw [step_jmp prog ω _ _ 20 (by rw [runList_pc ω _ _ _ str_hdrPar0, len_hdrPar0]; exact get_hdrPar1)
      (by simp [b_hdrPar0, runList, stepI, hs1', Function.update_apply, MatMulTimeLP.initState])
      (by simp [b_hdrPar0, runList, stepI, hs1', Function.update_apply])] at e
    rw [show (13:ℕ) = 13 + 0 from rfl, run_blk' ω _ _ _ split_hdrCommon0 str_hdrCommon0 13 len_hdrCommon0 _ _ 0
      (by rw [prelen_hdrCommon0])] at e
    rw [exec_zero] at e
    rw [e, hs1']
    simp only [b_hdrPar0, b_hdrCommon0, runList, stepI]
    refine ⟨?_, ?_, ?_, ?_⟩
    · trivial
    · trivial
    · simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; try rfl
    · constructor <;> simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false] <;>
        (try simp only [Lof, F0of, tagN]) <;> (first | omega | rfl)

end Phase1

section Loops

lemma loopIter_pc (body : List RAMInstruction) (ω : Tape) (h : ℕ) (hstr : ∀ ins ∈ body, straight ins) :
    ∀ i t (s : State), s.pc = h → (loopIter body ω h i t s).pc = h := by
  intro i
  induction i with
  | zero => intro t s hs; exact hs
  | succ i ih => intro t s _; exact ih _ _ rfl

lemma loopIter_inv (body : List RAMInstruction) (ω : Tape) (h t0 lim : ℕ) (Inv : ℕ → State → Prop)
    (hstep : ∀ j (s : State), Inv j s → j < lim →
      Inv (j + 1) ⟨h, (runList body ω (t0 + j * (body.length + 2) + 1) ⟨h + 2, s.R, s.N⟩).R,
        (runList body ω (t0 + j * (body.length + 2) + 1) ⟨h + 2, s.R, s.N⟩).N⟩) :
    ∀ i j (s : State), Inv j s → j + i ≤ lim →
      Inv (j + i) (loopIter body ω h i (t0 + j * (body.length + 2)) s) := by
  intro i
  induction i with
  | zero => intro j s hs _; simpa [loopIter] using hs
  | succ i ih =>
    intro j s hs hji
    simp only [loopIter]
    have h1 := hstep j s hs (by omega)
    have := ih (j + 1) _ h1 (by omega)
    rw [show j + 1 + i = j + (i + 1) by omega,
      show t0 + (j + 1) * (body.length + 2) = t0 + j * (body.length + 2) + body.length + 2 by ring] at this
    exact this

end Loops

section Phase2
variable {M : ℕ}

lemma body_of_split (A is B : List RAMInstruction) (hP : prog = A ++ (is ++ B)) (a : ℕ) (hA : A.length = a) :
    (prog.drop a).take is.length = is := by
  rw [hP, ← hA, List.drop_left, List.take_left']; rfl

def Inv2 (K : CycleParameters M) (w : Fin M → Field) (j : ℕ) (s : State) : Prop :=
  HdrN M K s.N ∧ s.N 8 = j ∧
  (∀ i, 1 ≤ i → i < Lof K + M → s.R i = (cycleInput K w).getD i 0) ∧
  (∀ i < j, s.R (Lof K + M + i) = (cycleInput K w).getD i 0) ∧
  (∀ i, Lof K + M + j ≤ i → s.R i = 0) ∧
  (j = 0 → s.R 0 = (cycleInput K w).getD 0 0)

lemma Lof_ge (K : CycleParameters M) (hM : 3 ≤ M) : 10 ≤ Lof K := by
  cases K <;> simp [Lof] <;> omega

lemma inv2_step (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t : ℕ) (j : ℕ) (s : State)
    (hs : Inv2 K w j s) (hj : j < Lof K) :
    Inv2 K w (j + 1) ⟨33, (runList b_copyBody0 ω t ⟨35, s.R, s.N⟩).R, (runList b_copyBody0 ω t ⟨35, s.R, s.N⟩).N⟩ := by
  obtain ⟨hN, h8, hlo, hcp, hhi, h0⟩ := hs
  have hRj : s.R j = (cycleInput K w).getD j 0 := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; exact h0 rfl
    · exact hlo j hj0 (by omega)
  simp only [b_copyBody0, runList, stepI]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [Function.update_apply, hN.n0, hN.n1, hN.n2, hN.n3, hN.n4, hN.n5, hN.n6, hN.n7,
      hN.n13, hN.n14, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20, hN.n21, hN.n22]
  · simp [Function.update_apply, h8, hN.n2]
  · intro i hi1 hi2
    simp only [Function.update_apply]
    rw [if_neg (by simp [h8, hN.n5]; omega), if_neg (by omega)]
    exact hlo i hi1 hi2
  · intro i hi
    simp only [Function.update_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos (by simp [h8, hN.n5]), h8, hRj, if_pos trivial]
    · rw [if_neg (by simp [h8, hN.n5]; omega), if_neg (by omega)]
      exact hcp i (by omega)
  · intro i hi
    simp only [Function.update_apply]
    rw [if_neg (by simp [h8, hN.n5]; omega), if_neg (by omega)]
    exact hhi i (by omega)
  · intro h; omega

lemma phase2 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) :
    let s := ramState prog (cycleInput K w) ω (29 + (Lof K * 6 + 2))
    s.pc = 40 ∧ Inv2 K w (Lof K) s := by
  intro s
  obtain ⟨hpc1, hR1, h81, hN1⟩ := phase1 K w ω
  set s1 := ramState prog (cycleInput K w) ω 29 with hs1
  have hinv0 : Inv2 K w 0 s1 := by
    refine ⟨hN1, h81, ?_, ?_, ?_, ?_⟩
    · intro i _ _; rw [hR1]; rfl
    · intro i hi; omega
    · intro i hi; rw [hR1]; exact inp_beyond K w i (by omega)
    · intro _; rw [hR1]; rfl
  have hloop := loop_run prog ω 33 40 8 4 b_copyBody0 get_copyHead0 get_copyHead1
    (body_of_split _ _ _ split_copyBody0 35 prelen_copyBody0) str_copyBody0
    (by rw [len_copyBody0]; exact get_copyJmp0) (Lof K) 29 s1 hpc1
  have hall : ∀ i ≤ Lof K, Inv2 K w i (loopIter b_copyBody0 ω 33 i 29 s1) := by
    intro i hi
    have := loopIter_inv b_copyBody0 ω 33 29 (Lof K) (Inv2 K w)
      (fun j s hs hj => inv2_step K w ω (29 + j * (b_copyBody0.length + 2) + 1) j s hs hj) i 0 s1 hinv0
      (by omega)
    simpa using this
  have e := hloop (fun i hi => ⟨(hall i hi).1.n3, (hall i hi).1.n2⟩)
    (fun i hi => by rw [(hall i hi.le).2.1, (hall i hi.le).1.n4]; exact hi)
    (by rw [(hall _ le_rfl).2.1, (hall _ le_rfl).1.n4]; exact lt_irrefl _)
  have hs : s = exec prog ω 29 s1 (Lof K * (b_copyBody0.length + 2) + 2) := by
    rw [len_copyBody0]; exact ramState_add prog (cycleInput K w) ω 29 _
  rw [hs, e]
  exact ⟨rfl, hall _ le_rfl⟩

end Phase2

section Phase3
variable {M : ℕ}

def p01 (p : Bool) : ℝ := if p then 1 else 0
def cv (M : ℕ) (η : ℝ) : ℝ :=
  Real.log ((Real.exp (η / M) + Real.exp (0 - η / M)) / (Real.exp (η / M) - Real.exp (0 - η / M))) / 2

/-- case constants: mu, q, alpha_s, beta_s, alpha_d, beta_d -/
structure CC where
  mu : ℝ
  q : ℝ
  as : ℝ
  bs : ℝ
  ad : ℝ
  bd : ℝ

def ccOf : CycleParameters M → CC
  | .ordinary _ => ⟨0, 0, 1, 0, 1, 0⟩
  | .parity η p => if 0 < η then ⟨0, p01 p, 1, 0, 1, 0⟩ else ⟨p01 p, 0, 0, 1, 0, p01 p⟩

def Cof (K : CycleParameters M) : ℕ := Lof K + M + Lof K + 9 * M + 9
def XPof (K : CycleParameters M) : ℕ := match K with
  | .ordinary _ => Lof K + M + 2
  | .parity _ _ => Cof K
def XSof : CycleParameters M → ℕ
  | .ordinary _ => 1
  | .parity _ _ => 0
def Xof (K : CycleParameters M) (j : ℕ) : ℝ := match K with
  | .ordinary k => if h : j < M then k ⟨j, h⟩ else 0
  | .parity η _ => if 0 < η then cv M η else 0

structure Mem3 (K : CycleParameters M) (w : Fin M → Field) (s : State) : Prop where
  hN : HdrN M K s.N
  n11 : s.N 11 = XPof K
  n12 : s.N 12 = XSof K
  cp : ∀ i < Lof K, s.R (Lof K + M + i) = (cycleInput K w).getD i 0
  c1 : s.R (Cof K + 1) = (ccOf K).mu
  c2 : s.R (Cof K + 2) = (ccOf K).q
  c3 : s.R (Cof K + 3) = (ccOf K).as
  c4 : s.R (Cof K + 4) = (ccOf K).bs
  c5 : s.R (Cof K + 5) = (ccOf K).ad
  c6 : s.R (Cof K + 6) = (ccOf K).bd
  x : ∀ j < M, s.R (XPof K + XSof K * j) = Xof K j

def T3of (K : CycleParameters M) : ℕ := match K with
  | .ordinary _ => 17
  | .parity η _ => if 0 < η then 38 else 24

end Phase3

section Phase3b
variable {M : ℕ}


lemma phase3_ord (k : Fin M → ℝ) (w : Fin M → Field) (ω : Tape) (hM : 3 ≤ M) :
    let K : CycleParameters M := .ordinary k
    let s := ramState prog (cycleInput K w) ω (29 + (Lof K * 6 + 2) + T3of K)
    s.pc = 111 ∧ Mem3 K w s := by
  intro K s
  obtain ⟨hpc2, hN, h8, hlo, hcp, hhi, h0⟩ := phase2 K w ω
  set s2 := ramState prog (cycleInput K w) ω (29 + (Lof K * 6 + 2)) with hs2
  have e : s = exec prog ω (29 + (Lof K * 6 + 2)) s2 (1 + (16 + 0)) := ramState_add prog _ ω _ _
  rw [exec_add, exec_one, step_nblt prog ω _ s2 1 2 95 (by rw [hpc2]; exact get_caseTest0),
    if_pos (by rw [hN.n1, hN.n2]; simp [K, tagN])] at e
  rw [run_blk' ω _ _ _ split_sord0 str_sord0 16 len_sord0 _ _ 0 (by rw [prelen_sord0]), exec_zero] at e
  rw [e]
  have hL := Lof_ge K hM
  have hLK : Lof K = 3 * M + 2 := rfl
  have hC : Cof K = Lof K + M + Lof K + 9 * M + 9 := rfl
  simp only [b_sord0, runList, stepI]
  refine ⟨trivial, ?_⟩
  constructor
  · constructor <;> simp [Function.update_apply, hN.n0, hN.n1, hN.n2, hN.n3, hN.n4, hN.n5, hN.n6, hN.n7,
      hN.n13, hN.n14, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20, hN.n21, hN.n22]
  · simp [Function.update_apply, hN.n5, hN.n16]; rfl
  · simp [Function.update_apply]; rfl
  · intro i hi
    simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
      hN.n14, hN.n2, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20]
    repeat rw [if_neg (by omega)]
    exact hcp i hi
  all_goals try (simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hN.n14, hN.n2, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20]; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); simp [ccOf, K]; done)
  intro j hj
  have hx : XPof K + XSof K * j = Lof K + M + (2 + j) := by simp [XPof, XSof, K]; omega
  rw [hx]
  simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    hN.n14, hN.n2, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20]
  repeat rw [if_neg (by omega)]
  rw [hcp (2 + j) (by omega)]
  have := inp_K k w ⟨j, hj⟩
  simp only at this
  rw [this]
  simp [Xof, K, hj]


set_option maxHeartbeats 8000000 in
lemma phase3_par (η : ℝ) (p : Bool) (w : Fin M → Field) (ω : Tape) (hM : 3 ≤ M) (hη : 0 ≤ η) :
    let K : CycleParameters M := .parity η p
    let s := ramState prog (cycleInput K w) ω (29 + (Lof K * 6 + 2) + T3of K)
    s.pc = 111 ∧ Mem3 K w s := by
  intro K s
  obtain ⟨hpc2, hN, h8, hlo, hcp, hhi, h0⟩ := phase2 K w ω
  set s2 := ramState prog (cycleInput K w) ω (29 + (Lof K * 6 + 2)) with hs2
  have hL := Lof_ge K hM
  have hLK : Lof K = 2 * M + 4 := rfl
  have hC : Cof K = Lof K + M + Lof K + 9 * M + 9 := rfl
  have hR2 : s2.R (Lof K + M + 2) = η := by rw [hcp 2 (by omega)]; exact (inp_eta η p w).1
  have hR3 : s2.R (Lof K + M + 3) = p01 p := by rw [hcp 3 (by omega)]; exact (inp_eta η p w).2
  have hRC : s2.R (Cof K) = 0 := hhi _ (by omega)
  -- case test and parameter loads
  have e1 : ∀ n, exec prog ω (29 + (Lof K * 6 + 2)) s2 (1 + (5 + n)) =
      exec prog ω (29 + (Lof K * 6 + 2) + 1 + 5)
        (runList b_parLoad0 ω (29 + (Lof K * 6 + 2) + 1) ⟨41, s2.R, s2.N⟩) n := by
    intro n
    rw [exec_add, exec_one, step_nblt prog ω _ s2 1 2 95 (by rw [hpc2]; exact get_caseTest0),
      if_neg (by rw [hN.n1, hN.n2]; simp [K, tagN]), hpc2,
      run_blk' ω _ _ _ split_parLoad0 str_parLoad0 5 len_parLoad0 _ _ n (by rw [prelen_parLoad0])]
  set s3 := runList b_parLoad0 ω (29 + (Lof K * 6 + 2) + 1) ⟨41, s2.R, s2.N⟩ with hs3
  have hs3pc : s3.pc = 46 := by rw [hs3, runList_pc ω _ _ _ str_parLoad0, len_parLoad0]
  have hs3N : s3.N = Function.update (Function.update s2.N 9 (s2.N 5 + s2.N 16)) 9 (s2.N 5 + s2.N 17) := by
    rw [hs3]; simp only [b_parLoad0, runList, stepI]; simp [Function.update_idem]
  have hs3R : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ 2 → s3.R a = s2.R a := by
    intro a h0 h1 h2
    rw [hs3]; simp only [b_parLoad0, runList, stepI]
    simp [Function.update_apply, h0, h1, h2]
  have hs3R1 : s3.R 1 = η := by
    rw [hs3]; simp only [b_parLoad0, runList, stepI]
    simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hN.n5, hN.n16]
    exact hR2
  have hs3R2 : s3.R 2 = p01 p := by
    rw [hs3]; simp only [b_parLoad0, runList, stepI]
    simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hN.n5, hN.n17]
    exact hR3
  have hs3R0 : s3.R 0 = 0 := by
    rw [hs3]; simp only [b_parLoad0, runList, stepI]; simp
  have hN3 : HdrN M K s3.N := by
    rw [hs3N]; constructor <;> simp [Function.update_apply, hN.n0, hN.n1, hN.n2, hN.n3, hN.n4, hN.n5, hN.n6,
      hN.n7, hN.n13, hN.n14, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20, hN.n21, hN.n22]
  have e : s = exec prog ω (29 + (Lof K * 6 + 2)) s2 (1 + (5 + (T3of K - 6))) := by
    rw [show 1 + (5 + (T3of K - 6)) = T3of K by simp only [T3of, K]; split_ifs <;> rfl]
    exact ramState_add prog _ ω _ _
  rw [e1] at e
  by_cases hpos : 0 < η
  · have hT : T3of K - 6 = 1 + (30 + (1 + 0)) := by simp [T3of, K, hpos]
    rw [hT, exec_add, exec_one, step_rblt prog ω _ s3 0 1 64 (by rw [hs3pc]; exact get_parTest0),
      if_pos (by rw [hs3R0, hs3R1]; exact hpos),
      run_blk' ω _ _ _ split_spos0 str_spos0 30 len_spos0 _ _ _ (by rw [prelen_spos0]), exec_add, exec_one] at e
    set s4 := runList b_spos0 ω (29 + (Lof K * 6 + 2) + 1 + 5 + 1) ⟨64, s3.R, s3.N⟩ with hs4
    have hs4N : ∀ r, r ≠ 9 → r ≠ 11 → r ≠ 12 → s4.N r = s3.N r := by
      intro r h9 h11 h12
      rw [hs4]; simp only [b_spos0, runList, stepI]
      simp only [Function.update_apply, h9, h11, h12, if_false]
    have hs4N11 : s4.N 11 = s3.N 14 + s3.N 3 := by
      rw [hs4]; simp only [b_spos0, runList, stepI]; simp
    have hs4N12 : s4.N 12 = 0 := by
      rw [hs4]; simp only [b_spos0, runList, stepI]; simp
    rw [step_jmp prog ω _ _ 111 (by rw [runList_pc ω _ _ _ str_spos0, len_spos0]; exact get_sposJmp0)
      (by rw [hs4N 3 (by decide) (by decide) (by decide)]; exact hN3.n3)
      (by rw [hs4N 2 (by decide) (by decide) (by decide)]; exact hN3.n2), exec_zero] at e
    rw [e]
    refine ⟨rfl, ?_⟩
    have hCs : ∀ c : ℕ, c < 10 → ∀ y, (c = Cof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
    have hCs' : ∀ c : ℕ, c < 10 → ∀ y, (Cof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
    rw [hs4]
    simp (config := {decide := true}) only [b_spos0, runList, stepI, Function.update_apply, ite_true, ite_false,
      hN3.n14, hN3.n2, hN3.n3, hN3.n16, hN3.n17, hN3.n18, hN3.n19, hN3.n20, hN3.n0, hs3R1, hs3R2, Nat.add_assoc,
      hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
    constructor
    case hN =>
      exact ⟨by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n0, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n1, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n2, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n3, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n4, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n5, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n6, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n7, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n13, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n14, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n16, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n17, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n18, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n19, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n20, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n21, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n22⟩
    case n11 => simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; show _ = Cof K; omega
    case n12 => simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; rfl
    all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, Nat.add_assoc, hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
    all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
    case cp => intro i hi; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [hs3R _ (by omega) (by omega) (by omega), ← Nat.add_assoc]; exact hcp i hi
    case x =>
      intro j hj
      have hx : XPof K + XSof K * j = Cof K := by simp [XPof, XSof, K]
      rw [hx]; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [Xof, K, hpos, cv]
    all_goals simp [ccOf, K, hpos]
  · have hT : T3of K - 6 = 1 + (16 + (1 + 0)) := by simp [T3of, K, hpos]
    rw [hT, exec_add, exec_one, step_rblt prog ω _ s3 0 1 64 (by rw [hs3pc]; exact get_parTest0),
      if_neg (by rw [hs3R0, hs3R1]; exact hpos), hs3pc,
      run_blk' ω _ _ _ split_szero0 str_szero0 16 len_szero0 _ _ _ (by rw [prelen_szero0]), exec_add, exec_one] at e
    set s4 := runList b_szero0 ω (29 + (Lof K * 6 + 2) + 1 + 5 + 1) ⟨46 + 1, s3.R, s3.N⟩ with hs4
    have hs4N : ∀ r, r ≠ 9 → r ≠ 11 → r ≠ 12 → s4.N r = s3.N r := by
      intro r h9 h11 h12
      rw [hs4]; simp only [b_szero0, runList, stepI]
      simp only [Function.update_apply, h9, h11, h12, if_false]
    have hs4N11 : s4.N 11 = s3.N 14 + s3.N 3 := by
      rw [hs4]; simp only [b_szero0, runList, stepI]; simp
    have hs4N12 : s4.N 12 = 0 := by
      rw [hs4]; simp only [b_szero0, runList, stepI]; simp
    rw [step_jmp prog ω _ _ 111 (by rw [runList_pc ω _ _ _ str_szero0, len_szero0]; exact get_szeroJmp0)
      (by rw [hs4N 3 (by decide) (by decide) (by decide)]; exact hN3.n3)
      (by rw [hs4N 2 (by decide) (by decide) (by decide)]; exact hN3.n2), exec_zero] at e
    rw [e]
    refine ⟨rfl, ?_⟩
    have hCs : ∀ c : ℕ, c < 10 → ∀ y, (c = Cof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
    have hCs' : ∀ c : ℕ, c < 10 → ∀ y, (Cof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
    rw [hs4]
    simp (config := {decide := true}) only [b_szero0, runList, stepI, Function.update_apply, ite_true, ite_false,
      hN3.n14, hN3.n2, hN3.n3, hN3.n16, hN3.n17, hN3.n18, hN3.n19, hN3.n20, hN3.n0, hs3R1, hs3R2, Nat.add_assoc,
      hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
    constructor
    case hN =>
      exact ⟨by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n0, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n1, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n2, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n3, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n4, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n5, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n6, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n7, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n13, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n14, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n16, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n17, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n18, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n19, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n20, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n21, by simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; exact hN3.n22⟩
    case n11 => simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; show _ = Cof K; omega
    case n12 => simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; rfl
    all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, Nat.add_assoc, hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
    all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
    case cp => intro i hi; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [hs3R _ (by omega) (by omega) (by omega), ← Nat.add_assoc]; exact hcp i hi
    case x =>
      intro j hj
      have hx : XPof K + XSof K * j = Cof K := by simp [XPof, XSof, K]
      rw [hx]; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hs3R _ (by omega) (by omega) (by omega), hRC]
      simp [Xof, K, hpos]
    all_goals simp [ccOf, K, hpos]

end Phase3b

section Phase4
variable {M : ℕ}

lemma phase3 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (hM : 3 ≤ M) (hv : ValidCycle K w) :
    let s := ramState prog (cycleInput K w) ω (29 + (Lof K * 6 + 2) + T3of K)
    s.pc = 111 ∧ Mem3 K w s := by
  cases K with
  | ordinary k => exact phase3_ord k w ω hM
  | parity η p => exact phase3_par η p w ω hM hv.1

def wv (w : Fin M → Field) (j : ℕ) : Field := if h : j < M then w ⟨j, h⟩ else .plus

def P0v (f : Field) : ℝ := (1 - ftag f * ftag f) * Real.exp (fval f) + ftag f * (ftag f + 1) / 2
def P1v (f : Field) : ℝ := (1 - ftag f * ftag f) * Real.exp (0 - fval f) + ftag f * (ftag f - 1) / 2
def ESv (K : CycleParameters M) (j : ℕ) : ℝ := (ccOf K).as * Real.exp (Xof K j) + (ccOf K).bs
def EDv (K : CycleParameters M) (j : ℕ) : ℝ := (ccOf K).ad * Real.exp (0 - Xof K j) + (ccOf K).bd

/-- N facts kept through the remaining phases -/
structure BaseN (M : ℕ) (K : CycleParameters M) (N : ℕ → ℕ) : Prop where
  n0 : N 0 = M
  n2 : N 2 = 1
  n3 : N 3 = 0
  n4 : N 4 = Lof K
  n5 : N 5 = Lof K + M
  n6 : N 6 = Lof K + M + Lof K
  n13 : N 13 = 9
  n14 : N 14 = Cof K
  n16 : N 16 = 2
  n17 : N 17 = 3
  n18 : N 18 = 4
  n19 : N 19 = 5
  n20 : N 20 = 6
  n21 : N 21 = 7
  n22 : N 22 = 8

def Aof (K : CycleParameters M) : ℕ := Lof K + M + Lof K

structure Inv4 (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) (s : State) : Prop where
  bN : BaseN M K s.N
  n8 : s.N 8 = k
  n7 : s.N 7 = Lof K + M + F0of K + 2 * k
  n10 : s.N 10 = Aof K + 9 * k
  n11 : s.N 11 = XPof K + XSof K * k
  n12 : s.N 12 = XSof K
  r1 : s.R 1 = (ccOf K).as
  r2 : s.R 2 = (ccOf K).bs
  r3 : s.R 3 = (ccOf K).ad
  r4 : s.R 4 = (ccOf K).bd
  cp : ∀ i < Lof K, s.R (Lof K + M + i) = (cycleInput K w).getD i 0
  c1 : s.R (Cof K + 1) = (ccOf K).mu
  c2 : s.R (Cof K + 2) = (ccOf K).q
  x : ∀ j < M, s.R (XPof K + XSof K * j) = Xof K j
  rec0 : ∀ j < k, s.R (Aof K + 9 * j) = P0v (wv w j)
  rec1 : ∀ j < k, s.R (Aof K + 9 * j + 1) = P1v (wv w j)
  rec2 : ∀ j < k, s.R (Aof K + 9 * j + 2) = ESv K j
  rec3 : ∀ j < k, s.R (Aof K + 9 * j + 3) = EDv K j

lemma XP_bound (K : CycleParameters M) (hM : 3 ≤ M) (j : ℕ) (hj : j < M) :
    XPof K + XSof K * j < Aof K ∨ XPof K + XSof K * j = Cof K := by
  cases K with
  | ordinary k => left; simp [XPof, XSof, Aof, Lof]; omega
  | parity η p => right; simp [XPof, XSof]

lemma F0_bound (K : CycleParameters M) (j : ℕ) (hj : j < M) : F0of K + 2 * j + 1 < Lof K := by
  cases K <;> simp [F0of, Lof] <;> omega

end Phase4

section Phase4b
variable {M : ℕ}

lemma BaseN.upd {K : CycleParameters M} {N : ℕ → ℕ} (h : BaseN M K N) (r v : ℕ)
    (hr : r = 1 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 23) :
    BaseN M K (Function.update N r v) := by
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  exact ⟨by simp [h.n0], by simp [h.n2], by simp [h.n3], by simp [h.n4], by simp [h.n5], by simp [h.n6],
    by simp [h.n13], by simp [h.n14], by simp [h.n16], by simp [h.n17], by simp [h.n18], by simp [h.n19],
    by simp [h.n20], by simp [h.n21], by simp [h.n22]⟩

lemma BaseN.ofHdr {K : CycleParameters M} {N : ℕ → ℕ} (h : HdrN M K N) : BaseN M K N :=
  ⟨h.n0, h.n2, h.n3, h.n4, h.n5, h.n6, h.n13, h.n14, h.n16, h.n17, h.n18, h.n19, h.n20, h.n21, h.n22⟩


set_option maxHeartbeats 4000000 in
lemma setupPre_eff (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t : ℕ) (s : State)
    (hM : 3 ≤ M) (hs : Mem3 K w s) :
    Inv4 K w 0 ⟨122, (runList b_setupPre0 ω t ⟨111, s.R, s.N⟩).R, (runList b_setupPre0 ω t ⟨111, s.R, s.N⟩).N⟩ := by
  obtain ⟨hN, h11, h12, hcp, hc1, hc2, hc3, hc4, hc5, hc6, hx⟩ := hs
  have hL := Lof_ge K hM
  have hC : Cof K = Lof K + M + Lof K + 9 * M + 9 := rfl
  have hA : Aof K = Lof K + M + Lof K := rfl
  simp only [b_setupPre0, runList, stepI]
  have hXP : Lof K + M ≤ XPof K := by cases K <;> simp [XPof, Cof] <;> omega
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact BaseN.ofHdr hN
  all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hN.n14,
    hN.n17, hN.n18, hN.n19, hN.n20, hN.n5, hN.n6, hN.n7, hN.n3]
  case n7 => omega
  case n10 => omega
  case n11 => simp [h11]
  case n12 => exact h12
  case r1 => exact hc3
  case r2 => exact hc4
  case r3 => exact hc5
  case r4 => exact hc6
  case cp => intro i hi; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hcp i hi
  case c1 => (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hc1
  case c2 => (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hc2
  case x => intro j hj; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hx j hj
  case rec0 => intro j hj; omega
  case rec1 => intro j hj; omega
  case rec2 => intro j hj; omega
  case rec3 => intro j hj; omega

end Phase4b

section Phase4c
variable {M : ℕ}

set_option maxHeartbeats 8000000 in
lemma setup_step (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t k : ℕ) (s : State)
    (hM : 3 ≤ M) (hs : Inv4 K w k s) (hk : k < M) :
    Inv4 K w (k + 1) ⟨122, (runList b_setupBody0 ω t ⟨124, s.R, s.N⟩).R,
      (runList b_setupBody0 ω t ⟨124, s.R, s.N⟩).N⟩ := by
  have hb := hs.bN
  have hL := Lof_ge K hM
  have hC : Cof K = Lof K + M + Lof K + 9 * M + 9 := rfl
  have hA : Aof K = Lof K + M + Lof K := rfl
  have hA20 : 20 ≤ Aof K := by omega
  have hXP : Lof K + M ≤ XPof K := by cases K <;> simp [XPof, Cof] <;> omega
  have hF := F0_bound K k hk
  have hfld := inp_field K w ⟨k, hk⟩
  have hwk : wv w k = w ⟨k, hk⟩ := by simp [wv, hk]
  have ht : s.R (Lof K + (M + (F0of K + 2 * k))) = ftag (wv w k) := by
    rw [show Lof K + (M + (F0of K + 2 * k)) = Lof K + M + (F0of K + 2 * k) by omega,
      hs.cp _ (by omega), hwk]; exact hfld.1
  have hv : s.R (Lof K + (M + (F0of K + (2 * k + 1)))) = fval (wv w k) := by
    rw [show Lof K + (M + (F0of K + (2 * k + 1))) = Lof K + M + (F0of K + 2 * k + 1) by omega,
      hs.cp _ (by omega), hwk]; exact hfld.2
  have hX : s.R (XPof K + XSof K * k) = Xof K k := hs.x k hk
  have hXk := XP_bound K hM k hk
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hLs : ∀ c : ℕ, c < 10 → ∀ y, (c = Lof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hLs' : ∀ c : ℕ, c < 10 → ∀ y, (Lof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hXs : ∀ c : ℕ, c < 10 → (XPof K + XSof K * k = c ↔ False) := fun c hc => ⟨fun h => by omega, False.elim⟩
  have hXa0 : (XPof K + XSof K * k = Aof K + 9 * k ↔ False) := ⟨fun h => by rcases hXk with h' | h' <;> omega, False.elim⟩
  have hXa1 : (XPof K + XSof K * k = Aof K + (9 * k + 1) ↔ False) :=
    ⟨fun h => by rcases hXk with h' | h' <;> omega, False.elim⟩
  simp (config := {decide := true}) only [b_setupBody0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hb.n2, hb.n3, hb.n13, hb.n16, hb.n17, hs.n7, hs.n10, hs.n11, hs.n12, hs.n8, Nat.add_zero, Nat.add_assoc,
    hs.r1, hs.r2, hs.r3, hs.r4, ht, hv, hX, hXa0, hXa1, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide), hLs 0 (by decide), hLs 1 (by decide), hLs 2 (by decide), hLs 3 (by decide), hLs 4 (by decide), hLs 5 (by decide), hLs 6 (by decide), hLs 7 (by decide), hLs 8 (by decide), hLs 9 (by decide), hLs' 0 (by decide), hLs' 1 (by decide), hLs' 2 (by decide), hLs' 3 (by decide), hLs' 4 (by decide), hLs' 5 (by decide), hLs' 6 (by decide), hLs' 7 (by decide), hLs' 8 (by decide), hLs' 9 (by decide), hXs 0 (by decide), hXs 1 (by decide), hXs 2 (by decide), hXs 3 (by decide), hXs 4 (by decide), hXs 5 (by decide), hXs 6 (by decide), hXs 7 (by decide), hXs 8 (by decide), hXs 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hb
  all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    Nat.add_zero, Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide), hLs 0 (by decide), hLs 1 (by decide), hLs 2 (by decide), hLs 3 (by decide), hLs 4 (by decide), hLs 5 (by decide), hLs 6 (by decide), hLs 7 (by decide), hLs 8 (by decide), hLs 9 (by decide), hLs' 0 (by decide), hLs' 1 (by decide), hLs' 2 (by decide), hLs' 3 (by decide), hLs' 4 (by decide), hLs' 5 (by decide), hLs' 6 (by decide), hLs' 7 (by decide), hLs' 8 (by decide), hLs' 9 (by decide), hXs 0 (by decide), hXs 1 (by decide), hXs 2 (by decide), hXs 3 (by decide), hXs 4 (by decide), hXs 5 (by decide), hXs 6 (by decide), hXs 7 (by decide), hXs 8 (by decide), hXs 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case n7 => ring
  case n10 => ring
  case n11 => ring
  case n12 => exact hs.n12
  case r1 => exact hs.r1
  case r2 => exact hs.r2
  case r3 => exact hs.r3
  case r4 => exact hs.r4
  case cp => intro i hi; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.cp i hi
  case c1 => exact hs.c1
  case c2 => exact hs.c2
  case x => intro j hj; have := XP_bound K hM j hj; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.x j hj
  case rec0 =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [P0v]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      exact hs.rec0 j (by omega)
  case rec1 =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [P1v]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.rec1 j (by omega)
  case rec2 =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [ESv]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.rec2 j (by omega)
  case rec3 =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [EDv]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.rec3 j (by omega)

end Phase4c

section Phase4d
variable {M : ℕ}

def T3e (K : CycleParameters M) : ℕ := 29 + (Lof K * 6 + 2) + T3of K
def T4e (K : CycleParameters M) : ℕ := T3e K + 11 + (M * (44 + 2) + 2)

lemma state_eta (s : State) : s = ⟨s.pc, s.R, s.N⟩ := rfl

lemma Inv4.of_RN {K : CycleParameters M} {w : Fin M → Field} {k : ℕ} {s s' : State} (h : Inv4 K w k s)
    (hR : s'.R = s.R) (hN : s'.N = s.N) : Inv4 K w k s' := by
  obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  rw [← hR, ← hN] at *
  exact ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

lemma phase4 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (hM : 3 ≤ M) (hv : ValidCycle K w) :
    let s := ramState prog (cycleInput K w) ω (T4e K)
    s.pc = 169 ∧ Inv4 K w M s := by
  intro s
  have hp3 := phase3 K w ω hM hv
  set s3 := ramState prog (cycleInput K w) ω (T3e K) with hs3
  have hpc3 : s3.pc = 111 := hp3.1
  have hm3 : Mem3 K w s3 := hp3.2
  have e : s = exec prog ω (T3e K) s3 (11 + (M * (b_setupBody0.length + 2) + 2)) := by
    rw [show s = ramState prog (cycleInput K w) ω (T3e K + (11 + (M * (b_setupBody0.length + 2) + 2))) by
      rw [len_setupBody0, show T3e K + (11 + (M * (44 + 2) + 2)) = T4e K by unfold T4e; ring]]
    exact ramState_add prog _ ω _ _
  rw [run_blk' ω _ _ _ split_setupPre0 str_setupPre0 11 len_setupPre0 _ _ _ (by rw [prelen_setupPre0]; exact hpc3)] at e
  have hs3' : s3 = ⟨111, s3.R, s3.N⟩ := by rw [state_eta s3, hpc3]
  rw [hs3'] at e
  set s4 := runList b_setupPre0 ω (T3e K) ⟨111, s3.R, s3.N⟩ with hs4
  have hinv0 : Inv4 K w 0 ⟨122, s4.R, s4.N⟩ := setupPre_eff K w ω _ s3 hM hm3
  have hpc4 : s4.pc = 122 := by rw [hs4, runList_pc ω _ _ _ str_setupPre0, len_setupPre0]
  have hs4' : s4 = ⟨122, s4.R, s4.N⟩ := by rw [state_eta s4, hpc4]
  rw [hs4'] at e
  have hall : ∀ i ≤ M, Inv4 K w i (loopIter b_setupBody0 ω 122 i (T3e K + 11) ⟨122, s4.R, s4.N⟩) := by
    intro i hi
    have := loopIter_inv b_setupBody0 ω 122 (T3e K + 11) M (Inv4 K w)
      (fun j s hs hj => setup_step K w ω _ j s hM hs hj) i 0 _ hinv0 (by omega)
    simpa using this
  have hloop := loop_run prog ω 122 169 8 0 b_setupBody0 get_setupHead0 get_setupHead1
    (body_of_split _ _ _ split_setupBody0 124 prelen_setupBody0) str_setupBody0
    (by rw [len_setupBody0]; exact get_setupJmp0) M (T3e K + 11) _ rfl
    (fun i hi => ⟨(hall i hi).bN.n3, (hall i hi).bN.n2⟩)
    (fun i hi => by rw [(hall i hi.le).n8, (hall i hi.le).bN.n0]; exact hi)
    (by rw [(hall _ le_rfl).n8, (hall _ le_rfl).bN.n0]; exact lt_irrefl _)
  rw [e, hloop]
  exact ⟨rfl, (hall M le_rfl).of_RN rfl rfl⟩

end Phase4d

section Phase5
variable {M : ℕ}

def ESf (K : CycleParameters M) (j : ℕ) : ℝ :=
  if j + 1 = M then (1 - (ccOf K).q) * ESv K j + (ccOf K).q * EDv K j else ESv K j
def EDf (K : CycleParameters M) (j : ℕ) : ℝ :=
  if j + 1 = M then ((1 - (ccOf K).q) * EDv K j + (ccOf K).q * ESv K j) * (1 - (ccOf K).mu) else EDv K j

structure Quad where
  b00 : ℝ
  b10 : ℝ
  b01 : ℝ
  b11 : ℝ

def bstep (mu P0 P1 ES ED : ℝ) (q : Quad) : Quad :=
  ⟨P0 * (ED * ((1 - mu) * q.b10 + mu * q.b11) + ES * q.b00),
   P1 * (ED * ((1 - mu) * q.b00 + mu * q.b01) + ES * q.b10),
   P0 * (ED * ((1 - mu) * q.b11) + ES * q.b01),
   P1 * (ED * ((1 - mu) * q.b01) + ES * q.b11)⟩

def BU (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) : Quad :=
  if k < M then bstep (ccOf K).mu (P0v (wv w k)) (P1v (wv w k)) (ESf K k) (EDf K k) (BU K w (k + 1))
  else ⟨1, (ccOf K).mu, (ccOf K).mu, 1⟩
termination_by M - k

lemma BU_M (K : CycleParameters M) (w : Fin M → Field) : BU K w M = ⟨1, (ccOf K).mu, (ccOf K).mu, 1⟩ := by
  rw [BU]; simp

lemma BU_lt (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) (hk : k < M) :
    BU K w k = bstep (ccOf K).mu (P0v (wv w k)) (P1v (wv w k)) (ESf K k) (EDf K k) (BU K w (k + 1)) := by
  rw [BU]; simp [hk]

structure Inv6 (K : CycleParameters M) (w : Fin M → Field) (j : ℕ) (s : State) : Prop where
  bN : BaseN M K s.N
  n8 : s.N 8 = j
  n10 : s.N 10 = Aof K + 9 * (M - j)
  r1 : s.R 1 = (ccOf K).mu
  r2 : s.R 2 = 1 - (ccOf K).mu
  rec0 : ∀ k < M, s.R (Aof K + 9 * k) = P0v (wv w k)
  rec1 : ∀ k < M, s.R (Aof K + 9 * k + 1) = P1v (wv w k)
  rec2 : ∀ k < M, s.R (Aof K + 9 * k + 2) = ESf K k
  rec3 : ∀ k < M, s.R (Aof K + 9 * k + 3) = EDf K k
  b00 : ∀ k, M - j ≤ k → k ≤ M → s.R (Aof K + 9 * k + 4) = (BU K w k).b00
  b10 : ∀ k, M - j ≤ k → k ≤ M → s.R (Aof K + 9 * k + 5) = (BU K w k).b10
  b01 : ∀ k, M - j ≤ k → k ≤ M → s.R (Aof K + 9 * k + 6) = (BU K w k).b01
  b11 : ∀ k, M - j ≤ k → k ≤ M → s.R (Aof K + 9 * k + 7) = (BU K w k).b11

lemma Inv6.of_RN {K : CycleParameters M} {w : Fin M → Field} {k : ℕ} {s s' : State} (h : Inv6 K w k s)
    (hR : s'.R = s.R) (hN : s'.N = s.N) : Inv6 K w k s' := by
  obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6⟩ := h
  rw [← hR, ← hN] at *
  exact ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6⟩

set_option maxHeartbeats 8000000 in
lemma fixup_eff (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t : ℕ) (s : State)
    (hM : 3 ≤ M) (hs : Inv4 K w M s) :
    Inv6 K w 0 ⟨204, (runList b_fixup0 ω t ⟨169, s.R, s.N⟩).R, (runList b_fixup0 ω t ⟨169, s.R, s.N⟩).N⟩ := by
  have hb := hs.bN
  have hL := Lof_ge K hM
  have hC : Cof K = Lof K + M + Lof K + 9 * M + 9 := rfl
  have hA : Aof K = Lof K + M + Lof K := rfl
  have hM1 : Aof K + 9 * M - 9 = Aof K + 9 * (M - 1) := by omega
  have hES : s.R (Aof K + 9 * (M - 1) + 2) = ESv K (M - 1) := hs.rec2 (M - 1) (by omega)
  have hED : s.R (Aof K + 9 * (M - 1) + 3) = EDv K (M - 1) := hs.rec3 (M - 1) (by omega)
  have hA20 : 20 ≤ Aof K := by omega
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hCs : ∀ c : ℕ, c < 10 → ∀ y, (c = Cof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hCs' : ∀ c : ℕ, c < 10 → ∀ y, (Cof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  simp (config := {decide := true}) only [b_fixup0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hb.n2, hb.n3, hb.n13, hb.n14, hb.n16, hb.n17, hb.n18, hb.n19, hb.n20, hb.n21, hs.n10, hs.n8, hM1,
    Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide), hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hb
  all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    hb.n2, hb.n3, hb.n13, hb.n14, hb.n16, hb.n17, hb.n18, hb.n19, hb.n20, hb.n21, hs.n10, hs.n8, hM1,
    Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide), hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case n10 => omega
  case r1 => exact hs.c1
  case r2 => rw [hs.c1]
  case rec0 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_zero (9 * k), ← Nat.add_assoc]; simpa using hs.rec0 k hk
  case rec1 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec1 k hk
  case rec2 =>
    intro k hk
    by_cases hkm : k = M - 1
    · subst hkm; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hs.c2, ← Nat.add_assoc, ← Nat.add_assoc, hES, hED]
      simp [ESf, show M - 1 + 1 = M by omega]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc, hs.rec2 k hk]
      simp [ESf, show k + 1 ≠ M by omega]
  case rec3 =>
    intro k hk
    by_cases hkm : k = M - 1
    · subst hkm; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hs.c2, hs.c1, ← Nat.add_assoc, ← Nat.add_assoc, hES, hED]
      simp [EDf, show M - 1 + 1 = M by omega]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc, hs.rec3 k hk]
      simp [EDf, show k + 1 ≠ M by omega]
  case b00 => intro k hk1 hk2; obtain rfl : k = M := by omega
              (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [BU_M]
  case b10 => intro k hk1 hk2; obtain rfl : k = M := by omega
              (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [BU_M, hs.c1]
  case b01 => intro k hk1 hk2; obtain rfl : k = M := by omega
              (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [BU_M, hs.c1]
  case b11 => intro k hk1 hk2; obtain rfl : k = M := by omega
              (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [BU_M]

end Phase5

section Phase6
variable {M : ℕ}

set_option maxHeartbeats 8000000 in
lemma back_step (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t j : ℕ) (s : State)
    (hM : 3 ≤ M) (hs : Inv6 K w j s) (hj : j < M) :
    Inv6 K w (j + 1) ⟨204, (runList b_backBody0 ω t ⟨206, s.R, s.N⟩).R,
      (runList b_backBody0 ω t ⟨206, s.R, s.N⟩).N⟩ := by
  have hb := hs.bN
  have hL := Lof_ge K hM
  have hA : Aof K = Lof K + M + Lof K := rfl
  have hA20 : 20 ≤ Aof K := by omega
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  set k := M - j - 1 with hk
  have hk9 : Aof K + 9 * (M - j) - 9 = Aof K + 9 * k := by omega
  have hkM : k < M := by omega
  have hk1 : M - j = k + 1 := by omega
  have hP0 : s.R (Aof K + 9 * k) = P0v (wv w k) := hs.rec0 k hkM
  have hP1 : s.R (Aof K + (9 * k + 1)) = P1v (wv w k) := by rw [← Nat.add_assoc]; exact hs.rec1 k hkM
  have hES : s.R (Aof K + (9 * k + 2)) = ESf K k := by rw [← Nat.add_assoc]; exact hs.rec2 k hkM
  have hED : s.R (Aof K + (9 * k + 3)) = EDf K k := by rw [← Nat.add_assoc]; exact hs.rec3 k hkM
  have hB0 : s.R (Aof K + (9 * (k + 1) + 4)) = (BU K w (k + 1)).b00 := by
    rw [← Nat.add_assoc]; exact hs.b00 (k + 1) (by omega) (by omega)
  have hB1 : s.R (Aof K + (9 * (k + 1) + 5)) = (BU K w (k + 1)).b10 := by
    rw [← Nat.add_assoc]; exact hs.b10 (k + 1) (by omega) (by omega)
  have hB2 : s.R (Aof K + (9 * (k + 1) + 6)) = (BU K w (k + 1)).b01 := by
    rw [← Nat.add_assoc]; exact hs.b01 (k + 1) (by omega) (by omega)
  have hB3 : s.R (Aof K + (9 * (k + 1) + 7)) = (BU K w (k + 1)).b11 := by
    rw [← Nat.add_assoc]; exact hs.b11 (k + 1) (by omega) (by omega)
  have hn10 : s.N 10 = Aof K + 9 * (k + 1) := by rw [hs.n10, hk1]
  have hk9' : Aof K + 9 * (k + 1) - 9 = Aof K + 9 * k := by omega
  simp (config := {decide := true}) only [b_backBody0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hb.n2, hb.n3, hb.n13, hb.n16, hb.n17, hb.n18, hb.n19, hb.n20, hb.n21, hn10, hs.n8, hk9', Nat.add_zero,
    Nat.add_assoc, hs.r1, hs.r2, hP0, hP1, hES, hED, hB0, hB1, hB2, hB3, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hb
  all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    Nat.add_zero, Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case n10 => omega
  case r1 => exact hs.r1
  case r2 => exact hs.r2
  case rec0 => intro k' hk'; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.rec0 k' hk'
  case rec1 => intro k' hk'; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec1 k' hk'
  case rec2 => intro k' hk'; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec2 k' hk'
  case rec3 => intro k' hk'; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec3 k' hk'
  case b00 =>
    intro k' h1 h2
    by_cases hkk : k' = k
    · subst hkk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [BU_lt K w _ hkM]; rfl
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.b00 k' (by omega) h2
  case b10 =>
    intro k' h1 h2
    by_cases hkk : k' = k
    · subst hkk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [BU_lt K w _ hkM]; rfl
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.b10 k' (by omega) h2
  case b01 =>
    intro k' h1 h2
    by_cases hkk : k' = k
    · subst hkk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [BU_lt K w _ hkM]; rfl
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.b01 k' (by omega) h2
  case b11 =>
    intro k' h1 h2
    by_cases hkk : k' = k
    · subst hkk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [BU_lt K w _ hkM]; rfl
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.b11 k' (by omega) h2

end Phase6

section Phase6b
variable {M : ℕ}

def T6e (K : CycleParameters M) : ℕ := T4e K + 35 + (M * (67 + 2) + 2)

lemma phase6 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (hM : 3 ≤ M) (hv : ValidCycle K w) :
    let s := ramState prog (cycleInput K w) ω (T6e K)
    s.pc = 274 ∧ Inv6 K w M s := by
  intro s
  have hp4 := phase4 K w ω hM hv
  set s4 := ramState prog (cycleInput K w) ω (T4e K) with hs4
  have hpc4 : s4.pc = 169 := hp4.1
  have e : s = exec prog ω (T4e K) s4 (35 + (M * (b_backBody0.length + 2) + 2)) := by
    rw [show s = ramState prog (cycleInput K w) ω (T4e K + (35 + (M * (b_backBody0.length + 2) + 2))) by
      rw [len_backBody0, show T4e K + (35 + (M * (67 + 2) + 2)) = T6e K by unfold T6e; ring]]
    exact ramState_add prog _ ω _ _
  rw [run_blk' ω _ _ _ split_fixup0 str_fixup0 35 len_fixup0 _ _ _ (by rw [prelen_fixup0]; exact hpc4)] at e
  have hs4' : s4 = ⟨169, s4.R, s4.N⟩ := by rw [state_eta s4, hpc4]
  rw [hs4'] at e
  set s5 := runList b_fixup0 ω (T4e K) ⟨169, s4.R, s4.N⟩ with hs5
  have hinv0 : Inv6 K w 0 ⟨204, s5.R, s5.N⟩ := fixup_eff K w ω _ s4 hM hp4.2
  have hpc5 : s5.pc = 204 := by rw [hs5, runList_pc ω _ _ _ str_fixup0, len_fixup0]
  have hs5' : s5 = ⟨204, s5.R, s5.N⟩ := by rw [state_eta s5, hpc5]
  rw [hs5'] at e
  have hall : ∀ i ≤ M, Inv6 K w i (loopIter b_backBody0 ω 204 i (T4e K + 35) ⟨204, s5.R, s5.N⟩) := by
    intro i hi
    have := loopIter_inv b_backBody0 ω 204 (T4e K + 35) M (Inv6 K w)
      (fun j s hs hj => back_step K w ω _ j s hM hs hj) i 0 _ hinv0 (by omega)
    simpa using this
  have hloop := loop_run prog ω 204 274 8 0 b_backBody0 get_backHead0 get_backHead1
    (body_of_split _ _ _ split_backBody0 206 prelen_backBody0) str_backBody0
    (by rw [len_backBody0]; exact get_backJmp0) M (T4e K + 35) _ rfl
    (fun i hi => ⟨(hall i hi).bN.n3, (hall i hi).bN.n2⟩)
    (fun i hi => by rw [(hall i hi.le).n8, (hall i hi.le).bN.n0]; exact hi)
    (by rw [(hall _ le_rfl).n8, (hall _ le_rfl).bN.n0]; exact lt_irrefl _)
  rw [e, hloop]
  exact ⟨rfl, (hall M le_rfl).of_RN rfl rfl⟩

end Phase6b

section Phase7
variable {M : ℕ}

def b2r (b : Bool) : ℝ := if b then 1 else 0

lemma floor_ind (d : ℝ) : (0:ℝ) - ((Int.floor (d / (d * d + 1)) : ℤ) : ℝ) = b2r (decide (d < 0)) := by
  have hpos : 0 < d * d + 1 := by nlinarith
  unfold b2r
  by_cases hd : d < 0
  · rw [decide_eq_true hd, if_pos rfl]
    have h1 : Int.floor (d / (d * d + 1)) = -1 := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hpos]; push_cast; nlinarith
      · rw [div_lt_iff₀ hpos]; push_cast; nlinarith
    rw [h1]; norm_num
  · rw [decide_eq_false hd, if_neg (by simp)]
    have h1 : Int.floor (d / (d * d + 1)) = 0 := by
      rw [Int.floor_eq_iff]
      push_neg at hd
      constructor
      · push_cast; exact div_nonneg hd hpos.le
      · rw [div_lt_iff₀ hpos]; push_cast; nlinarith
    rw [h1]; norm_num

def tauP (K : CycleParameters M) (k : ℕ) : ℕ :=
  if k = 0 then T6e K + 11 else T6e K + 25 + 89 * (k - 1) + 66

def uP (K : CycleParameters M) (ω : Tape) (k : ℕ) : ℝ := (ω (tauP K k)).2

def xP (mu : ℝ) (σ : ℕ → Bool) : ℕ → ℝ
  | 0 => (1 - mu) * b2r (σ 0)
  | j + 1 => xP mu σ j + mu * ((b2r (σ j) - b2r (σ (j + 1))) * (b2r (σ j) - b2r (σ (j + 1)))) * (1 - xP mu σ j)

/-- the program's conditional probability at step `k` -/
def cP (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) (σ : ℕ → Bool) : ℝ :=
  let mu := (ccOf K).mu
  if k = 0 then ((1 - mu) * (BU K w 0).b11 + mu * (BU K w 0).b10) /
      ((1 - mu) * (BU K w 0).b11 + mu * (BU K w 0).b10 + (BU K w 0).b00)
  else
    let a := b2r (σ (k - 1))
    let x := xP mu σ (k - 1)
    let phiA := (1 - a) * P0v (wv w (k - 1)) + a * P1v (wv w (k - 1))
    let gT := x + mu * ((1 - a) * (1 - x))
    let gF := x + mu * (a * (1 - x))
    let num := phiA * ((a * ESf K (k - 1) + (1 - a) * EDf K (k - 1)) * (1 - mu * x * (1 - a))) *
      ((1 - gT) * (BU K w k).b10 + gT * (BU K w k).b11)
    let den := phiA * (((1 - a) * ESf K (k - 1) + a * EDf K (k - 1)) * (1 - mu * x * a)) *
      ((1 - gF) * (BU K w k).b00 + gF * (BU K w k).b01)
    num / (num + den)

lemma xP_congr (mu : ℝ) (σ σ' : ℕ → Bool) (j : ℕ) (h : ∀ i ≤ j, σ i = σ' i) : xP mu σ j = xP mu σ' j := by
  induction j with
  | zero => simp [xP, h 0 le_rfl]
  | succ j ih => simp only [xP]; rw [ih (fun i hi => h i (by omega)), h j (by omega), h (j+1) le_rfl]

lemma cP_congr (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) (σ σ' : ℕ → Bool)
    (h : ∀ i < k, σ i = σ' i) : cP K w k σ = cP K w k σ' := by
  unfold cP
  split_ifs with hk
  · rfl
  · simp only
    rw [h (k - 1) (by omega), xP_congr _ σ σ' (k - 1) (fun i hi => h i (by omega))]

def seqP (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (k : ℕ) : Bool :=
  decide (uP K ω k - cP K w k (fun j => if h : j < k then seqP K w ω j else false) < 0)
termination_by k

lemma seqP_eq (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (k : ℕ) :
    seqP K w ω k = decide (uP K ω k - cP K w k (seqP K w ω) < 0) := by
  rw [seqP]
  congr 3
  apply cP_congr
  intro i hi
  simp [hi]

def dP (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (k : ℕ) : ℝ :=
  uP K ω k - cP K w k (seqP K w ω)

end Phase7

section Phase7b
variable {M : ℕ}

structure Inv8 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (i : ℕ) (s : State) : Prop where
  bN : BaseN M K s.N
  n8 : s.N 8 = i + 1
  n10 : s.N 10 = Aof K + 9 * i
  r1 : s.R 1 = (ccOf K).mu
  r8 : s.R 8 = b2r (seqP K w ω i)
  r9 : s.R 9 = xP (ccOf K).mu (seqP K w ω) i
  rec0 : ∀ k < M, s.R (Aof K + 9 * k) = P0v (wv w k)
  rec1 : ∀ k < M, s.R (Aof K + 9 * k + 1) = P1v (wv w k)
  rec2 : ∀ k < M, s.R (Aof K + 9 * k + 2) = ESf K k
  rec3 : ∀ k < M, s.R (Aof K + 9 * k + 3) = EDf K k
  b00 : ∀ k ≤ M, s.R (Aof K + 9 * k + 4) = (BU K w k).b00
  b10 : ∀ k ≤ M, s.R (Aof K + 9 * k + 5) = (BU K w k).b10
  b01 : ∀ k ≤ M, s.R (Aof K + 9 * k + 6) = (BU K w k).b01
  b11 : ∀ k ≤ M, s.R (Aof K + 9 * k + 7) = (BU K w k).b11
  ob : ∀ k ≤ i, s.R (Aof K + 9 * k + 8) = dP K w ω k

lemma Inv8.of_RN {K : CycleParameters M} {w : Fin M → Field} {ω : Tape} {k : ℕ} {s s' : State}
    (h : Inv8 K w ω k s) (hR : s'.R = s.R) (hN : s'.N = s.N) : Inv8 K w ω k s' := by
  obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [← hR, ← hN] at *
  exact ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8⟩

set_option maxHeartbeats 8000000 in
lemma fwd0_eff (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (s : State)
    (hM : 3 ≤ M) (hs : Inv6 K w M s) :
    Inv8 K w ω 0 ⟨299, (runList b_fwd00 ω (T6e K) ⟨274, s.R, s.N⟩).R,
      (runList b_fwd00 ω (T6e K) ⟨274, s.R, s.N⟩).N⟩ := by
  have hb := hs.bN
  have hL := Lof_ge K hM
  have hA : Aof K = Lof K + M + Lof K := rfl
  have hA20 : 20 ≤ Aof K := by omega
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hn10 : s.N 10 = Aof K := by rw [hs.n10]; simp
  have hB0 : s.R (Aof K + 4) = (BU K w 0).b00 := by simpa using hs.b00 0 (by omega) (by omega)
  have hB1 : s.R (Aof K + 5) = (BU K w 0).b10 := by simpa using hs.b10 0 (by omega) (by omega)
  have hB3 : s.R (Aof K + 7) = (BU K w 0).b11 := by simpa using hs.b11 0 (by omega) (by omega)
  have hu : (ω (T6e K + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)).2 = uP K ω 0 := rfl
  have hc0 : ∀ σ : ℕ → Bool, cP K w 0 σ = ((1 - (ccOf K).mu) * (BU K w 0).b11 + (ccOf K).mu * (BU K w 0).b10) /
      ((1 - (ccOf K).mu) * (BU K w 0).b11 + (ccOf K).mu * (BU K w 0).b10 + (BU K w 0).b00) := by
    intro σ; simp [cP]
  have hs0 : seqP K w ω 0 = decide (uP K ω 0 - ((1 - (ccOf K).mu) * (BU K w 0).b11 + (ccOf K).mu * (BU K w 0).b10) /
      ((1 - (ccOf K).mu) * (BU K w 0).b11 + (ccOf K).mu * (BU K w 0).b10 + (BU K w 0).b00) < 0) := by
    rw [seqP_eq, hc0]
  simp (config := {decide := true}) only [b_fwd00, runList, stepI, Function.update_apply, ite_true, ite_false,
    hb.n2, hb.n3, hb.n13, hb.n16, hb.n17, hb.n18, hb.n19, hb.n20, hb.n21, hb.n22, hn10, hs.n8, Nat.add_zero,
    Nat.add_assoc, hs.r1, hs.r2, hB0, hB1, hB3, hu, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hb
  all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    Nat.add_zero, Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case n10 => rw [hn10]; simp
  case r1 => exact hs.r1
  case r8 => simp only [add_zero]; rw [floor_ind, hs0]
  case r9 => rw [floor_ind]; simp only [xP]; rw [hs0]
  case rec0 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.rec0 k hk
  case rec1 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec1 k hk
  case rec2 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec2 k hk
  case rec3 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec3 k hk
  case b00 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b00 k (by omega) hk
  case b10 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b10 k (by omega) hk
  case b01 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b01 k (by omega) hk
  case b11 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b11 k (by omega) hk
  case ob =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, ite_true]
    unfold dP; rw [hc0]

end Phase7b

section Phase8
variable {M : ℕ}

set_option maxHeartbeats 16000000 in
lemma fwd_step (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (i : ℕ) (s : State) (t : ℕ)
    (ht : t = T6e K + 25 + i * (87 + 2) + 1)
    (hM : 3 ≤ M) (hs : Inv8 K w ω i s) (hi : i + 1 < M) :
    Inv8 K w ω (i + 1) ⟨299, (runList b_fwdBody0 ω t ⟨301, s.R, s.N⟩).R,
      (runList b_fwdBody0 ω t ⟨301, s.R, s.N⟩).N⟩ := by
  have hb := hs.bN
  have hL := Lof_ge K hM
  have hA : Aof K = Lof K + M + Lof K := rfl
  have hA20 : 20 ≤ Aof K := by omega
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hP0 : s.R (Aof K + 9 * i) = P0v (wv w i) := hs.rec0 i (by omega)
  have hP1 : s.R (Aof K + (9 * i + 1)) = P1v (wv w i) := by rw [← Nat.add_assoc]; exact hs.rec1 i (by omega)
  have hES : s.R (Aof K + (9 * i + 2)) = ESf K i := by rw [← Nat.add_assoc]; exact hs.rec2 i (by omega)
  have hED : s.R (Aof K + (9 * i + 3)) = EDf K i := by rw [← Nat.add_assoc]; exact hs.rec3 i (by omega)
  have hB0 : s.R (Aof K + (9 * i + (9 + 4))) = (BU K w (i + 1)).b00 := by
    rw [show Aof K + (9 * i + (9 + 4)) = Aof K + 9 * (i + 1) + 4 by ring]; exact hs.b00 (i + 1) (by omega)
  have hB1 : s.R (Aof K + (9 * i + (9 + 5))) = (BU K w (i + 1)).b10 := by
    rw [show Aof K + (9 * i + (9 + 5)) = Aof K + 9 * (i + 1) + 5 by ring]; exact hs.b10 (i + 1) (by omega)
  have hB2 : s.R (Aof K + (9 * i + (9 + 6))) = (BU K w (i + 1)).b01 := by
    rw [show Aof K + (9 * i + (9 + 6)) = Aof K + 9 * (i + 1) + 6 by ring]; exact hs.b01 (i + 1) (by omega)
  have hB3 : s.R (Aof K + (9 * i + (9 + 7))) = (BU K w (i + 1)).b11 := by
    rw [show Aof K + (9 * i + (9 + 7)) = Aof K + 9 * (i + 1) + 7 by ring]; exact hs.b11 (i + 1) (by omega)
  have hu : (ω (t + 65)).2 = uP K ω (i + 1) := by
    unfold uP tauP; rw [if_neg (by omega), ht]; congr 2; omega
  have hdP : ∀ d : ℝ, d = dP K w ω (i + 1) →
      (0:ℝ) - ((Int.floor (d / (d * d + 1)) : ℤ) : ℝ) = b2r (seqP K w ω (i + 1)) := by
    intro d hd; rw [floor_ind, hd, seqP_eq]; rfl
  simp (config := {decide := true}) only [b_fwdBody0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hb.n2, hb.n3, hb.n13, hb.n16, hb.n17, hb.n18, hb.n19, hb.n20, hb.n21, hb.n22, hs.n10, hs.n8, Nat.add_zero,
    Nat.add_assoc, Nat.reduceAdd, hu, hs.r1, hs.r8, hs.r9, hP0, hP1, hES, hED, hB0, hB1, hB2, hB3, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hb
  all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    Nat.add_zero, Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case n10 => ring
  case r1 => exact hs.r1
  case r8 =>
    simp only [add_zero]
    rw [hdP _ (by unfold dP cP; simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false])]
  case r9 =>
    rw [hdP _ (by unfold dP cP; simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false])]
    rfl
  case rec0 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.rec0 k hk
  case rec1 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec1 k hk
  case rec2 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec2 k hk
  case rec3 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec3 k hk
  case b00 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b00 k hk
  case b10 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b10 k hk
  case b01 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b01 k hk
  case b11 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b11 k hk
  case ob =>
    intro k hk
    by_cases hki : k = i + 1
    · subst hki
      rw [if_pos (by ring)]
      unfold dP cP; simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.ob k (by omega)

end Phase8

section Phase8b
variable {M : ℕ}

def T8e (K : CycleParameters M) : ℕ := T6e K + 25 + ((M - 1) * (87 + 2) + 2)

lemma phase8 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (hM : 3 ≤ M) (hv : ValidCycle K w) :
    let s := ramState prog (cycleInput K w) ω (T8e K)
    s.pc = 389 ∧ Inv8 K w ω (M - 1) s := by
  intro s
  have hp6 := phase6 K w ω hM hv
  set s6 := ramState prog (cycleInput K w) ω (T6e K) with hs6
  have hpc6 : s6.pc = 274 := hp6.1
  have e : s = exec prog ω (T6e K) s6 (25 + ((M - 1) * (b_fwdBody0.length + 2) + 2)) := by
    rw [show s = ramState prog (cycleInput K w) ω (T6e K + (25 + ((M - 1) * (b_fwdBody0.length + 2) + 2))) by
      rw [len_fwdBody0, show T6e K + (25 + ((M - 1) * (87 + 2) + 2)) = T8e K by unfold T8e; ring]]
    exact ramState_add prog _ ω _ _
  rw [run_blk' ω _ _ _ split_fwd00 str_fwd00 25 len_fwd00 _ _ _ (by rw [prelen_fwd00]; exact hpc6)] at e
  have hs6' : s6 = ⟨274, s6.R, s6.N⟩ := by rw [state_eta s6, hpc6]
  rw [hs6'] at e
  set s7 := runList b_fwd00 ω (T6e K) ⟨274, s6.R, s6.N⟩ with hs7
  have hinv0 : Inv8 K w ω 0 ⟨299, s7.R, s7.N⟩ := fwd0_eff K w ω s6 hM hp6.2
  have hpc7 : s7.pc = 299 := by rw [hs7, runList_pc ω _ _ _ str_fwd00, len_fwd00]
  have hs7' : s7 = ⟨299, s7.R, s7.N⟩ := by rw [state_eta s7, hpc7]
  rw [hs7'] at e
  have hall : ∀ i ≤ M - 1, Inv8 K w ω i (loopIter b_fwdBody0 ω 299 i (T6e K + 25) ⟨299, s7.R, s7.N⟩) := by
    intro i hi
    have := loopIter_inv b_fwdBody0 ω 299 (T6e K + 25) (M - 1) (Inv8 K w ω)
      (fun j s hs hj => fwd_step K w ω j s _ (by rw [len_fwdBody0]) hM hs (by omega)) i 0 _ hinv0 (by omega)
    simpa using this
  have hloop := loop_run prog ω 299 389 8 0 b_fwdBody0 get_fwdHead0 get_fwdHead1
    (body_of_split _ _ _ split_fwdBody0 301 prelen_fwdBody0) str_fwdBody0
    (by rw [len_fwdBody0]; exact get_fwdJmp0) (M - 1) (T6e K + 25) _ rfl
    (fun i hi => ⟨(hall i hi).bN.n3, (hall i hi).bN.n2⟩)
    (fun i hi => by rw [(hall i hi.le).n8, (hall i hi.le).bN.n0]; omega)
    (by rw [(hall _ le_rfl).n8, (hall _ le_rfl).bN.n0]; omega)
  rw [e, hloop]
  exact ⟨rfl, (hall (M - 1) le_rfl).of_RN rfl rfl⟩

end Phase8b

section Phase9
variable {M : ℕ}

structure Inv9 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (j : ℕ) (s : State) : Prop where
  bN : BaseN M K s.N
  n8 : s.N 8 = j
  n10 : s.N 10 = Aof K + 9 * j + 8
  n23 : s.N 23 = Lof K + j
  ob : ∀ k < M, s.R (Aof K + 9 * k + 8) = dP K w ω k
  out : ∀ k < j, s.R (Lof K + k) = dP K w ω k

lemma Inv9.of_RN {K : CycleParameters M} {w : Fin M → Field} {ω : Tape} {k : ℕ} {s s' : State}
    (h : Inv9 K w ω k s) (hR : s'.R = s.R) (hN : s'.N = s.N) : Inv9 K w ω k s' := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  rw [← hR, ← hN] at *
  exact ⟨a, b, c, d, e, f⟩

set_option maxHeartbeats 4000000 in
lemma out_step (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (j t : ℕ) (s : State)
    (hM : 3 ≤ M) (hs : Inv9 K w ω j s) (hj : j < M) :
    Inv9 K w ω (j + 1) ⟨392, (runList b_outBody0 ω t ⟨394, s.R, s.N⟩).R,
      (runList b_outBody0 ω t ⟨394, s.R, s.N⟩).N⟩ := by
  have hb := hs.bN
  have hL := Lof_ge K hM
  have hA : Aof K = Lof K + M + Lof K := rfl
  have hOB : s.R (Aof K + (9 * j + 8)) = dP K w ω j := by rw [← Nat.add_assoc]; exact hs.ob j hj
  simp (config := {decide := true}) only [b_outBody0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hb.n2, hb.n13, hs.n10, hs.n23, hs.n8, Nat.add_assoc, hOB]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hb
  all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, Nat.add_assoc]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case n10 => ring
  case ob => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.ob k hk
  case out =>
    intro k hk
    by_cases hkj : k = j
    · subst hkj; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.out k (by omega)

def T9e (K : CycleParameters M) : ℕ := T8e K + 3 + (M * (5 + 2) + 2)

lemma phase9 (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (hM : 3 ≤ M) (hv : ValidCycle K w) :
    let s := ramState prog (cycleInput K w) ω (T9e K)
    s.pc = 400 ∧ ∀ k < M, s.R (Lof K + k) = dP K w ω k := by
  intro s
  have hp8 := phase8 K w ω hM hv
  set s8 := ramState prog (cycleInput K w) ω (T8e K) with hs8
  have hpc8 : s8.pc = 389 := hp8.1
  have h8 := hp8.2
  have e : s = exec prog ω (T8e K) s8 (3 + (M * (b_outBody0.length + 2) + 2)) := by
    rw [show s = ramState prog (cycleInput K w) ω (T8e K + (3 + (M * (b_outBody0.length + 2) + 2))) by
      rw [len_outBody0, show T8e K + (3 + (M * (5 + 2) + 2)) = T9e K by unfold T9e; ring]]
    exact ramState_add prog _ ω _ _
  rw [run_blk' ω _ _ _ split_outPre0 str_outPre0 3 len_outPre0 _ _ _ (by rw [prelen_outPre0]; exact hpc8)] at e
  have hs8' : s8 = ⟨389, s8.R, s8.N⟩ := by rw [state_eta s8, hpc8]
  rw [hs8'] at e
  set s9 := runList b_outPre0 ω (T8e K) ⟨389, s8.R, s8.N⟩ with hs9
  have hinv0 : Inv9 K w ω 0 ⟨392, s9.R, s9.N⟩ := by
    have hb := h8.bN
    rw [hs9]
    simp (config := {decide := true}) only [b_outPre0, runList, stepI, Function.update_apply, ite_true, ite_false,
      hb.n3, hb.n4, hb.n6, hb.n22]
    constructor
    case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hb
    all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]
    case n10 => simp [Aof]
    case ob => intro k hk; exact h8.ob k (by omega)
    case out => intro k hk; omega
  have hpc9 : s9.pc = 392 := by rw [hs9, runList_pc ω _ _ _ str_outPre0, len_outPre0]
  have hs9' : s9 = ⟨392, s9.R, s9.N⟩ := by rw [state_eta s9, hpc9]
  rw [hs9'] at e
  have hall : ∀ i ≤ M, Inv9 K w ω i (loopIter b_outBody0 ω 392 i (T8e K + 3) ⟨392, s9.R, s9.N⟩) := by
    intro i hi
    have := loopIter_inv b_outBody0 ω 392 (T8e K + 3) M (Inv9 K w ω)
      (fun j s hs hj => out_step K w ω j _ s hM hs hj) i 0 _ hinv0 (by omega)
    simpa using this
  have hloop := loop_run prog ω 392 400 8 0 b_outBody0 get_outHead0 get_outHead1
    (body_of_split _ _ _ split_outBody0 394 prelen_outBody0) str_outBody0
    (by rw [len_outBody0]; exact get_outJmp0) M (T8e K + 3) _ rfl
    (fun i hi => ⟨(hall i hi).bN.n3, (hall i hi).bN.n2⟩)
    (fun i hi => by rw [(hall i hi.le).n8, (hall i hi.le).bN.n0]; exact hi)
    (by rw [(hall _ le_rfl).n8, (hall _ le_rfl).bN.n0]; exact lt_irrefl _)
  rw [e, hloop]
  exact ⟨rfl, (hall M le_rfl).out⟩

end Phase9

section Glue1
variable {M : ℕ}

lemma P0v_eq (f : Field) : P0v f = ff f false := by
  cases f <;> simp [P0v, ff, ftag, fval, spin] <;> norm_num

lemma P1v_eq (f : Field) : P1v f = ff f true := by
  cases f <;> simp [P1v, ff, ftag, fval, spin] <;> norm_num

lemma wv_fin (w : Fin M → Field) (k : ℕ) (hk : k < M) : wv w k = w ⟨k, hk⟩ := by simp [wv, hk]

lemma P0v_phi (w : Fin M → Field) (k : ℕ) (hk : k < M) : P0v (wv w k) = phiF w k false := by
  rw [wv_fin w k hk, P0v_eq]; simp [phiF, hk]

lemma P1v_phi (w : Fin M → Field) (k : ℕ) (hk : k < M) : P1v (wv w k) = phiF w k true := by
  rw [wv_fin w k hk, P1v_eq]; simp [phiF, hk]

/-- in cyclic mode the backward messages are the abstract messages -/
lemma BU_cyc (K : CycleParameters M) (w : Fin M → Field) (hM : 1 ≤ M) (hmu : (ccOf K).mu = 0) :
    ∀ d k, k + d = M - 1 →
      (BU K w k).b00 = beta (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) gc M k false false ∧
      (BU K w k).b10 = beta (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) gc M k true false ∧
      (BU K w k).b01 = beta (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) gc M k false true ∧
      (BU K w k).b11 = beta (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) gc M k true true := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk' : k = M - 1 := by omega
    subst hk'
    rw [BU_lt K w _ (by omega), show M - 1 + 1 = M by omega, BU_M]
    simp only [bstep, hmu, beta_last _ _ _ _ _ hM, Lc, Eab, P0v_phi w _ (by omega : M - 1 < M),
      P1v_phi w _ (by omega : M - 1 < M)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  | succ d ih =>
    intro k hk
    obtain ⟨h0, h1, h2, h3⟩ := ih (k + 1) (by omega)
    rw [BU_lt K w _ (by omega)]
    simp only [bstep, hmu, beta_step (M := M) _ _ _ k (by omega), Fintype.sum_bool, Fc, gc, Eab, ← h0, ← h1, ← h2, ← h3,
      P0v_phi w _ (by omega : k < M), P1v_phi w _ (by omega : k < M)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

end Glue1

section Glue2
variable {M : ℕ}

lemma BU_jump (K : CycleParameters M) (w : Fin M → Field) (hM : 1 ≤ M) (hmu : (ccOf K).mu = 1)
    (hES : ∀ k < M, ESf K k = 1) (hED : ∀ k, k + 1 < M → EDf K k = 1) (hEDl : EDf K (M - 1) = 0) :
    ∀ d k, k + d = M - 1 →
      (BU K w k).b00 = beta (Fj w) (Lj w) gj M k false false ∧
      (BU K w k).b10 = beta (Fj w) (Lj w) gj M k true false ∧
      (BU K w k).b01 = beta (Fj w) (Lj w) gj M k false true ∧
      (BU K w k).b11 = beta (Fj w) (Lj w) gj M k true true := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk' : k = M - 1 := by omega
    subst hk'
    rw [BU_lt K w _ (by omega), show M - 1 + 1 = M by omega, BU_M]
    simp only [bstep, hmu, beta_last _ _ _ _ _ hM, Lj, hES (M - 1) (by omega), hEDl,
      P0v_phi w _ (by omega : M - 1 < M), P1v_phi w _ (by omega : M - 1 < M)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  | succ d ih =>
    intro k hk
    obtain ⟨h0, h1, h2, h3⟩ := ih (k + 1) (by omega)
    rw [BU_lt K w _ (by omega)]
    have hg : ∀ x a b : Bool, gj k x a b = (if a = b then x else true) := by
      intro x a b; cases x <;> cases a <;> cases b <;> rfl
    simp (config := {decide := true}) only [bstep, hmu, beta_step (M := M) _ _ _ k (by omega), Fintype.sum_bool,
      Fj, hg, ite_true, ite_false, ← h0, ← h1, ← h2, ← h3,
      P0v_phi w _ (by omega : k < M), P1v_phi w _ (by omega : k < M), hES k (by omega), hED k (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end Glue2

section Glue3
variable {M : ℕ}

lemma xP_zero (σ : ℕ → Bool) : ∀ j, xP 0 σ j = b2r (σ 0) := by
  intro j; induction j with
  | zero => simp [xP]
  | succ j ih => simp [xP, ih]

lemma b2r_cases (b : Bool) : (b = true ∧ b2r b = 1) ∨ (b = false ∧ b2r b = 0) := by
  cases b <;> simp [b2r]

lemma cP_cab_cyc (K : CycleParameters M) (w : Fin M → Field) (hM : 1 ≤ M) (hmu : (ccOf K).mu = 0)
    (k : ℕ) (hk : k < M) (σ : ℕ → Bool) (s : Spins M) (hs : ∀ j < M, sp s j = σ j) :
    cP K w k σ = cab (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) x0c gc M k s := by
  have hB := fun k (hk : k < M) => BU_cyc K w hM hmu (M - 1 - k) k (by omega)
  unfold cP cab
  by_cases hk0 : k = 0
  · subst hk0
    simp only [if_true, hmu]
    obtain ⟨h0, h1, h2, h3⟩ := hB 0 (by omega)
    rw [h0, h1, h3]
    simp [x0c]
  · simp only [hk0, if_false, hmu]
    obtain ⟨h0, h1, h2, h3⟩ := hB k hk
    rw [h0, h1, h2, h3, xP_zero, hid_cyc, hs (k - 1) (by omega), hs 0 (by omega),
      P0v_phi w _ (by omega : k - 1 < M), P1v_phi w _ (by omega : k - 1 < M)]
    simp only [Fc, Eab, gc]
    cases σ (k - 1) <;> cases σ 0 <;> simp [b2r] <;> ring_nf

end Glue3

section Glue4
variable {M : ℕ}

lemma xP_one (σ : ℕ → Bool) (s : Spins M) (hs : ∀ j < M, sp s j = σ j) :
    ∀ j < M, xP 1 σ j = b2r (hid x0j gj s j) := by
  intro j
  induction j with
  | zero => intro _; simp [xP, hid, x0j, b2r]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    simp only [xP, hid, gj, h1, hs j (by omega), hs (j + 1) hj]
    cases hid x0j gj s j <;> cases σ j <;> cases σ (j + 1) <;> simp [b2r]

lemma cP_cab_jump (K : CycleParameters M) (w : Fin M → Field) (hM : 1 ≤ M) (hmu : (ccOf K).mu = 1)
    (hES : ∀ k < M, ESf K k = 1) (hED : ∀ k, k + 1 < M → EDf K k = 1) (hEDl : EDf K (M - 1) = 0)
    (k : ℕ) (hk : k < M) (σ : ℕ → Bool) (s : Spins M) (hs : ∀ j < M, sp s j = σ j) :
    cP K w k σ = cab (Fj w) (Lj w) x0j gj M k s := by
  have hB := fun k (hk : k < M) => BU_jump K w hM hmu hES hED hEDl (M - 1 - k) k (by omega)
  unfold cP cab
  by_cases hk0 : k = 0
  · subst hk0
    simp only [if_true, hmu]
    obtain ⟨h0, h1, h2, h3⟩ := hB 0 (by omega)
    rw [h0, h1, h3]
    simp [x0j]
  · simp only [hk0, if_false, hmu]
    obtain ⟨h0, h1, h2, h3⟩ := hB k hk
    rw [h0, h1, h2, h3, xP_one σ s hs (k - 1) (by omega), hs (k - 1) (by omega),
      P0v_phi w _ (by omega : k - 1 < M), P1v_phi w _ (by omega : k - 1 < M),
      hES (k - 1) (by omega), hED (k - 1) (by omega)]
    simp only [Fj, gj]
    cases hid x0j gj s (k - 1) <;> cases σ (k - 1) <;> simp [b2r] <;> ring_nf

end Glue4

section Glue5
variable {M : ℕ}

lemma wgt_cyc_congr (hM : 1 ≤ M) (w : Fin M → Field) (Es Ed Es' Ed' : ℕ → ℝ)
    (h1 : ∀ k < M, Es k = Es' k) (h2 : ∀ k < M, Ed k = Ed' k) (s : Spins M) :
    wgt (Fc w Es Ed) (Lc w Es Ed) x0c gc s = wgt (Fc w Es' Ed') (Lc w Es' Ed') x0c gc s := by
  rw [wgt_cyc hM, wgt_cyc hM]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [Eab]; rw [h1 k k.isLt, h2 k k.isLt]

lemma wgt_cyc_exp (hM : 1 ≤ M) (w : Fin M → Field) (Es Ed : ℕ → ℝ) (Kf : Fin M → ℝ)
    (h1 : ∀ k : Fin M, Es k = Real.exp (Kf k)) (h2 : ∀ k : Fin M, Ed k = Real.exp (-Kf k)) (s : Spins M) :
    wgt (Fc w Es Ed) (Lc w Es Ed) x0c gc s = cycleWeight Kf w s := by
  rw [wgt_cycleWeight hM Kf w s]
  apply wgt_cyc_congr hM
  · intro k hk; rw [h1 ⟨k, hk⟩]; simp [hk]
  · intro k hk; rw [h2 ⟨k, hk⟩]; simp [hk]

lemma normalize_smul {A : Type} [Fintype A] (f : A → ℝ) (c : ℝ) (hc : c ≠ 0) :
    normalize (fun x => c * f x) = normalize f := by
  funext x
  unfold normalize
  rw [← Finset.mul_sum]
  by_cases h : ∑ y, f y = 0
  · simp [h]
  · field_simp

lemma cv_eq (M : ℕ) (η : ℝ) : cv M η = coupling M η := by
  unfold cv coupling
  rw [Real.cosh_eq, Real.sinh_eq, zero_sub]
  rw [show (Real.exp (η / M) + Real.exp (-(η / M))) / 2 / ((Real.exp (η / M) - Real.exp (-(η / M))) / 2) =
    (Real.exp (η / M) + Real.exp (-(η / M))) / (Real.exp (η / M) - Real.exp (-(η / M))) by
    rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]]
  ring

end Glue5

section Glue6
variable {M : ℕ}

lemma tauP_inj (K : CycleParameters M) : Function.Injective (fun k : Fin M => tauP K k.val) := by
  intro a b h
  simp only [tauP] at h
  apply Fin.ext
  split_ifs at h with h1 h2 h2 <;> omega

lemma phiF_nonneg (w : Fin M → Field) (k : ℕ) (a : Bool) : 0 ≤ phiF w k a := by
  unfold phiF; split_ifs
  · exact ff_nonneg _ _
  · rfl

lemma sp_out (K : CycleParameters M) (w : Fin M → Field) (out : Tape → Spins M)
    (hout : ∀ ω k, out ω k = seqP K w ω k.val) (ω : Tape) : ∀ j < M, sp (out ω) j = seqP K w ω j := by
  intro j hj; unfold sp; rw [dif_pos hj, hout]

lemma hout_seq (K : CycleParameters M) (w : Fin M → Field) (out : Tape → Spins M)
    (hout : ∀ ω k, out ω k = seqP K w ω k.val) (c : ℕ → Spins M → ℝ)
    (hc : ∀ ω (k : Fin M), cP K w k.val (seqP K w ω) = c k.val (out ω)) :
    ∀ ω k, out ω k = decide ((ω ((fun k : Fin M => tauP K k.val) k)).2 - c k.val (out ω) < 0) := by
  intro ω k
  rw [hout, seqP_eq, hc]; rfl

lemma law_cyc (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M) (hmu : (ccOf K).mu = 0)
    (hnn : ∀ k < M, 0 ≤ ESf K k ∧ 0 ≤ EDf K k) (κ : ℝ) (hκ : 0 < κ)
    (hspec : ∀ s, specWeight K w s = κ * wgt (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) x0c gc s)
    (hv : ValidCycle K w) (out : Tape → Spins M) (hout : ∀ ω k, out ω k = seqP K w ω k.val)
    (hm : Measurable out) : tapeLaw.map out = specLaw K w := by
  have hM1 : 1 ≤ M := by omega
  have hF : ∀ k x a b, 0 ≤ Fc w (ESf K) (EDf K) k x a b := by
    intro k x a b; unfold Fc
    by_cases hk : k < M
    · apply mul_nonneg (phiF_nonneg w k a); unfold Eab; split_ifs
      · exact (hnn k hk).1
      · exact (hnn k hk).2
    · simp [phiF, hk]
  have hL : ∀ a x, 0 ≤ Lc w (ESf K) (EDf K) a x := fun a x => hF (M - 1) x a x
  have hZ : 0 < ∑ s : Spins M, wgt (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) x0c gc s := by
    have h := hv.2
    simp only [hspec, ← Finset.mul_sum] at h
    exact pos_of_mul_pos_right h hκ.le
  rw [sampler_law _ _ _ _ hM1 hF hL hZ (fun k : Fin M => tauP K k.val) (tauP_inj K) out
    (hout_seq K w out hout _ (fun ω k => cP_cab_cyc K w hM1 hmu k.val k.isLt _ _ (sp_out K w out hout ω))) hm]
  unfold specLaw specProb
  congr 1
  rw [show specWeight K w = fun s => κ * wgt (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) x0c gc s from
    funext hspec, normalize_smul _ _ hκ.ne']

lemma law_jump (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M) (hmu : (ccOf K).mu = 1)
    (hES : ∀ k < M, ESf K k = 1) (hED : ∀ k, k + 1 < M → EDf K k = 1) (hEDl : EDf K (M - 1) = 0)
    (κ : ℝ) (hκ : 0 < κ) (hspec : ∀ s, specWeight K w s = κ * wgt (Fj w) (Lj w) x0j gj s)
    (hv : ValidCycle K w) (out : Tape → Spins M) (hout : ∀ ω k, out ω k = seqP K w ω k.val)
    (hm : Measurable out) : tapeLaw.map out = specLaw K w := by
  have hM1 : 1 ≤ M := by omega
  have hF : ∀ k x a b, 0 ≤ Fj w k x a b := by
    intro k x a b; unfold Fj; apply mul_nonneg (phiF_nonneg w k a); split_ifs <;> norm_num
  have hL : ∀ a x, 0 ≤ Lj w a x := fun a x => phiF_nonneg w _ a
  have hZ : 0 < ∑ s : Spins M, wgt (Fj w) (Lj w) x0j gj s := by
    have h := hv.2
    simp only [hspec, ← Finset.mul_sum] at h
    exact pos_of_mul_pos_right h hκ.le
  rw [sampler_law _ _ _ _ hM1 hF hL hZ (fun k : Fin M => tauP K k.val) (tauP_inj K) out
    (hout_seq K w out hout _ (fun ω k => cP_cab_jump K w hM1 hmu hES hED hEDl k.val k.isLt _ _
      (sp_out K w out hout ω))) hm]
  unfold specLaw specProb
  congr 1
  rw [show specWeight K w = fun s => κ * wgt (Fj w) (Lj w) x0j gj s from funext hspec,
    normalize_smul _ _ hκ.ne']

end Glue6

section Glue7
variable {M : ℕ}

lemma case_law (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M) (hv : ValidCycle K w)
    (out : Tape → Spins M) (hout : ∀ ω k, out ω k = seqP K w ω k.val) (hm : Measurable out) :
    tapeLaw.map out = specLaw K w := by
  have hM1 : 1 ≤ M := by omega
  cases K with
  | ordinary k =>
    have hEs : ∀ j : Fin M, ESf (.ordinary k : CycleParameters M) j.val = Real.exp (k j) := by
      intro j; simp [ESf, ESv, EDv, ccOf, Xof, j.isLt]
    have hEd : ∀ j : Fin M, EDf (.ordinary k : CycleParameters M) j.val = Real.exp (-k j) := by
      intro j; simp [EDf, ESv, EDv, ccOf, Xof, j.isLt]
    refine law_cyc _ w hM rfl ?_ 1 one_pos ?_ hv out hout hm
    · intro j hj
      exact ⟨by rw [hEs ⟨j, hj⟩]; positivity, by rw [hEd ⟨j, hj⟩]; positivity⟩
    · intro s; rw [one_mul, wgt_cyc_exp hM1 w _ _ k hEs hEd]; rfl
  | parity η p =>
    by_cases hη : 0 < η
    · have hEs : ∀ j : Fin M, ESf (.parity η p : CycleParameters M) j.val = Real.exp (signedCoupling η p j) := by
        intro j
        simp only [ESf, ESv, EDv, ccOf, Xof, hη, if_true, signedCoupling, cv_eq]
        by_cases hj : j.val + 1 = M
        · cases p <;> simp [hj, p01]
        · simp [hj]
      have hEd : ∀ j : Fin M, EDf (.parity η p : CycleParameters M) j.val = Real.exp (-signedCoupling η p j) := by
        intro j
        simp only [EDf, ESv, EDv, ccOf, Xof, hη, if_true, signedCoupling, cv_eq]
        by_cases hj : j.val + 1 = M
        · cases p <;> simp [hj, p01]
        · simp [hj]
      refine law_cyc _ w hM (by simp [ccOf, hη]) ?_ 1 one_pos ?_ hv out hout hm
      · intro j hj
        exact ⟨by rw [hEs ⟨j, hj⟩]; positivity, by rw [hEd ⟨j, hj⟩]; positivity⟩
      · intro s
        rw [one_mul, wgt_cyc_exp hM1 w _ _ _ hEs hEd]
        simp [specWeight, pathCycleWeight, hη.ne']
    · have hη0 : η = 0 := le_antisymm (not_lt.1 hη) hv.1
      subst hη0
      cases p with
      | false =>
        have hE1 : ∀ k < M, ESf (.parity 0 false : CycleParameters M) k = 1 := by
          intro k hk; simp [ESf, ESv, EDv, ccOf, p01]
        have hE2 : ∀ k < M, EDf (.parity 0 false : CycleParameters M) k = 0 := by
          intro k hk; simp [EDf, ESv, EDv, ccOf, p01]
        refine law_cyc _ w hM (by simp [ccOf, p01]) ?_ (1 / 2) (by norm_num) ?_ hv out hout hm
        · intro k hk; rw [hE1 k hk, hE2 k hk]; norm_num
        · intro s
          rw [wgt_cyc_congr hM1 w _ _ (fun _ => 1) (fun _ => 0) hE1 hE2]
          exact wgt_zero_false hM1 w s
      | true =>
        refine law_jump _ w hM (by simp [ccOf, p01]) ?_ ?_ ?_ (1 / (2 * M)) (by positivity) ?_ hv out hout hm
        · intro k hk; simp [ESf, ESv, EDv, ccOf, p01]
        · intro k hk; simp [EDf, ESv, EDv, ccOf, p01]; omega
        · simp [EDf, ESv, EDv, ccOf, p01]; omega
        · intro s; exact wgt_zero_true hM1 w s

end Glue7

section Final1
variable {M : ℕ}

lemma halted_stay (input : List ℝ) (ω : Tape) (t : ℕ) (hpc : (ramState prog input ω t).pc = 400) :
    ∀ n, ramState prog input ω (t + n) = ramState prog input ω t := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, ramState, ih, ramStep_eq prog ω _ _ _ (by rw [hpc]; exact get_fin0)]
    rfl

lemma T9_bound (K : CycleParameters M) (hM : 3 ≤ M) : T9e K + 1 ≤ 300 * M := by
  have hL : Lof K ≤ 3 * M + 2 := by cases K <;> simp [Lof] <;> omega
  have hT3 : T3of K ≤ 38 := by
    cases K with
    | ordinary k => simp [T3of]
    | parity η p => simp only [T3of]; split_ifs <;> omega
  unfold T9e T8e T6e T4e T3e
  have : (M - 1) * (87 + 2) ≤ M * 89 := by
    have := Nat.sub_le M 1; nlinarith
  nlinarith

lemma out_eq (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (hM : 3 ≤ M) (hv : ValidCycle K w) :
    spinsOutput prog (cycleInput K w) (300 * M) M ω = fun k => seqP K w ω k.val := by
  funext k
  obtain ⟨hpc, hout⟩ := phase9 K w ω hM hv
  unfold spinsOutput
  have hT := T9_bound K hM
  rw [show 300 * M = T9e K + (300 * M - T9e K) by omega, halted_stay _ ω _ hpc, inp_len, hout k k.isLt, seqP_eq]
  rfl

lemma seqP_meas (K : CycleParameters M) (w : Fin M → Field) : ∀ k, Measurable (fun ω => seqP K w ω k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hc : (fun ω => cP K w k (seqP K w ω)) = (fun v : Fin k → Bool =>
        cP K w k (fun j => if h : j < k then v ⟨j, h⟩ else false)) ∘ (fun ω (j : Fin k) => seqP K w ω j.val) := by
      funext ω; simp only [Function.comp]
      apply cP_congr; intro i hi; simp [hi]
    have hm : Measurable (fun ω => cP K w k (seqP K w ω)) := by
      rw [hc]
      exact (measurable_of_countable _).comp (measurable_pi_lambda _ (fun j => ih j.val j.isLt))
    have hu : Measurable (fun ω : Tape => uP K ω k) :=
      measurable_snd.comp (measurable_pi_apply _)
    have hset : MeasurableSet {ω : Tape | uP K ω k - cP K w k (seqP K w ω) < 0} :=
      measurableSet_lt (hu.sub hm) measurable_const
    have he : (fun ω => seqP K w ω k) = fun ω => decide (uP K ω k - cP K w k (seqP K w ω) < 0) := by
      funext ω; exact seqP_eq K w ω k
    rw [he]
    apply measurable_to_countable'
    intro b
    cases b
    · have : (fun ω => decide (uP K ω k - cP K w k (seqP K w ω) < 0)) ⁻¹' {false} =
          {ω : Tape | uP K ω k - cP K w k (seqP K w ω) < 0}ᶜ := by
        ext ω; simp
      rw [this]; exact hset.compl
    · have : (fun ω => decide (uP K ω k - cP K w k (seqP K w ω) < 0)) ⁻¹' {true} =
          {ω : Tape | uP K ω k - cP K w k (seqP K w ω) < 0} := by
        ext ω; simp
      rw [this]; exact hset

end Final1

section Adm
lemma rat0 : ∃ q : ℚ, (0:ℝ) = (q:ℝ) := ⟨0, by simp⟩
lemma rat1 : ∃ q : ℚ, (1:ℝ) = (q:ℝ) := ⟨1, by simp⟩
lemma rat2 : ∃ q : ℚ, (2:ℝ) = (q:ℝ) := ⟨2, by norm_num⟩
lemma adm_hdr0 : ∀ i ∈ b_hdr0, AllowedInstruction i := by
  simp only [b_hdr0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_hdr1 : ∀ i ∈ b_hdr1, AllowedInstruction i := by
  simp only [b_hdr1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_hdrPar0 : ∀ i ∈ b_hdrPar0, AllowedInstruction i := by
  simp only [b_hdrPar0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_hdrPar1 : ∀ i ∈ b_hdrPar1, AllowedInstruction i := by
  simp only [b_hdrPar1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_hdrOrd0 : ∀ i ∈ b_hdrOrd0, AllowedInstruction i := by
  simp only [b_hdrOrd0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_hdrCommon0 : ∀ i ∈ b_hdrCommon0, AllowedInstruction i := by
  simp only [b_hdrCommon0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_copyHead0 : ∀ i ∈ b_copyHead0, AllowedInstruction i := by
  simp only [b_copyHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_copyHead1 : ∀ i ∈ b_copyHead1, AllowedInstruction i := by
  simp only [b_copyHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_copyBody0 : ∀ i ∈ b_copyBody0, AllowedInstruction i := by
  simp only [b_copyBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_copyJmp0 : ∀ i ∈ b_copyJmp0, AllowedInstruction i := by
  simp only [b_copyJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_caseTest0 : ∀ i ∈ b_caseTest0, AllowedInstruction i := by
  simp only [b_caseTest0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_parLoad0 : ∀ i ∈ b_parLoad0, AllowedInstruction i := by
  simp only [b_parLoad0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_parTest0 : ∀ i ∈ b_parTest0, AllowedInstruction i := by
  simp only [b_parTest0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_szero0 : ∀ i ∈ b_szero0, AllowedInstruction i := by
  simp only [b_szero0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_szeroJmp0 : ∀ i ∈ b_szeroJmp0, AllowedInstruction i := by
  simp only [b_szeroJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_spos0 : ∀ i ∈ b_spos0, AllowedInstruction i := by
  simp only [b_spos0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_sposJmp0 : ∀ i ∈ b_sposJmp0, AllowedInstruction i := by
  simp only [b_sposJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_sord0 : ∀ i ∈ b_sord0, AllowedInstruction i := by
  simp only [b_sord0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_setupPre0 : ∀ i ∈ b_setupPre0, AllowedInstruction i := by
  simp only [b_setupPre0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_setupHead0 : ∀ i ∈ b_setupHead0, AllowedInstruction i := by
  simp only [b_setupHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_setupHead1 : ∀ i ∈ b_setupHead1, AllowedInstruction i := by
  simp only [b_setupHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_setupBody0 : ∀ i ∈ b_setupBody0, AllowedInstruction i := by
  simp only [b_setupBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_setupJmp0 : ∀ i ∈ b_setupJmp0, AllowedInstruction i := by
  simp only [b_setupJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_fixup0 : ∀ i ∈ b_fixup0, AllowedInstruction i := by
  simp only [b_fixup0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_backHead0 : ∀ i ∈ b_backHead0, AllowedInstruction i := by
  simp only [b_backHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_backHead1 : ∀ i ∈ b_backHead1, AllowedInstruction i := by
  simp only [b_backHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_backBody0 : ∀ i ∈ b_backBody0, AllowedInstruction i := by
  simp only [b_backBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_backJmp0 : ∀ i ∈ b_backJmp0, AllowedInstruction i := by
  simp only [b_backJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_fwd00 : ∀ i ∈ b_fwd00, AllowedInstruction i := by
  simp only [b_fwd00, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_fwdHead0 : ∀ i ∈ b_fwdHead0, AllowedInstruction i := by
  simp only [b_fwdHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_fwdHead1 : ∀ i ∈ b_fwdHead1, AllowedInstruction i := by
  simp only [b_fwdHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_fwdBody0 : ∀ i ∈ b_fwdBody0, AllowedInstruction i := by
  simp only [b_fwdBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_fwdJmp0 : ∀ i ∈ b_fwdJmp0, AllowedInstruction i := by
  simp only [b_fwdJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_outPre0 : ∀ i ∈ b_outPre0, AllowedInstruction i := by
  simp only [b_outPre0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_outHead0 : ∀ i ∈ b_outHead0, AllowedInstruction i := by
  simp only [b_outHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_outHead1 : ∀ i ∈ b_outHead1, AllowedInstruction i := by
  simp only [b_outHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_outBody0 : ∀ i ∈ b_outBody0, AllowedInstruction i := by
  simp only [b_outBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_outJmp0 : ∀ i ∈ b_outJmp0, AllowedInstruction i := by
  simp only [b_outJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_fin0 : ∀ i ∈ b_fin0, AllowedInstruction i := by
  simp only [b_fin0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_app {A B : RAMProgram} (hA : ∀ i ∈ A, AllowedInstruction i) (hB : ∀ i ∈ B, AllowedInstruction i) :
    ∀ i ∈ A ++ B, AllowedInstruction i := by
  intro i hi; rcases List.mem_append.1 hi with h | h
  · exact hA i h
  · exact hB i h
lemma adm_prog : Admissible prog := by
  unfold Admissible prog
  exact adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_hdr0) adm_hdr1) adm_hdrPar0) adm_hdrPar1) adm_hdrOrd0) adm_hdrCommon0) adm_copyHead0) adm_copyHead1) adm_copyBody0) adm_copyJmp0) adm_caseTest0) adm_parLoad0) adm_parTest0) adm_szero0) adm_szeroJmp0) adm_spos0) adm_sposJmp0) adm_sord0) adm_setupPre0) adm_setupHead0) adm_setupHead1) adm_setupBody0) adm_setupJmp0) adm_fixup0) adm_backHead0) adm_backHead1) adm_backBody0) adm_backJmp0) adm_fwd00) adm_fwdHead0) adm_fwdHead1) adm_fwdBody0) adm_fwdJmp0) adm_outPre0) adm_outHead0) adm_outHead1) adm_outBody0) adm_outJmp0) adm_fin0
end Adm

theorem prop15_main : ∃ (P : RAMProgram) (C : ℕ), Admissible P ∧ 0 < C ∧
    ∀ M : ℕ, 3 ≤ M → ∀ (K : CycleParameters M) (w : Fin M → Field),
      ValidCycle K w → SamplesCycle P (C * M) K w := by
  refine ⟨prog, 300, adm_prog, by norm_num, ?_⟩
  intro M hM K w hv
  have hout : ∀ ω, spinsOutput prog (cycleInput K w) (300 * M) M ω = fun k => seqP K w ω k.val :=
    fun ω => out_eq K w ω hM hv
  have hm : Measurable (spinsOutput prog (cycleInput K w) (300 * M) M) := by
    rw [show spinsOutput prog (cycleInput K w) (300 * M) M = fun ω => fun k : Fin M => seqP K w ω k.val from
      funext hout]
    exact measurable_pi_lambda _ (fun k => seqP_meas K w k.val)
  refine ⟨?_, hm, ?_⟩
  · intro ω
    refine ⟨T9e K, T9_bound K hM, ?_⟩
    right
    rw [(phase9 K w ω hM hv).1]
    exact get_fin0
  · exact case_law K w hM hv _ (fun ω k => by rw [hout ω]) hm

end TFIMPhaseDiagram.Classical.S15P

open TFIMPhaseDiagram.Classical in
theorem solution : ∃ (P : RAMProgram) (C : ℕ), Admissible P ∧ 0 < C ∧
  ∀ M : ℕ, 3 ≤ M → ∀ (K : CycleParameters M) (w : Fin M → Field),
    ValidCycle K w → SamplesCycle P (C*M) K w := TFIMPhaseDiagram.Classical.S15P.prop15_main
