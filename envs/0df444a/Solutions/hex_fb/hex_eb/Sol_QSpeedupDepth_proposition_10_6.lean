-- Prove2me | solution 1 for QSpeedupDepth.proposition_10_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:21:07.86105+00:00
-- url     : https://prove2.me/submissions/80136bcd-1e1d-4366-99fc-32659de162a1

import Mathlib
import Definitions.hex_2d.hex_d5.Def_QSpeedupDepth_HeavyHitters

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open QSpeedupDepth

namespace P106

variable {α : Type}

/-- every call uses the parameters `(ε, γ)`, and every path makes at most `K` calls -/
def CallsLE (ε γ : ℝ) : EstAlg α → ℕ → Prop
  | .ret _, _ => True
  | .call _ _ ε' γ' k, K => 1 ≤ K ∧ ε' = ε ∧ γ' = γ ∧ ∀ v, CallsLE ε γ (k v) (K - 1)

lemma CallsLE.mono {ε γ : ℝ} : ∀ (a : EstAlg α) (K K' : ℕ), K ≤ K' → CallsLE ε γ a K →
    CallsLE ε γ a K'
  | .ret _, _, _, _, _ => trivial
  | .call lo hi ε' γ' k, K, K', hK, ⟨h1, h2, h3, h4⟩ =>
      ⟨by omega, h2, h3, fun v => CallsLE.mono (k v) (K - 1) (K' - 1) (by omega) (h4 v)⟩

lemma cost_of_calls (T : ℝ → ℝ → ℝ) (hT : ∀ e g, 0 ≤ T e g) {ε γ : ℝ} :
    ∀ (a : EstAlg α) (K : ℕ) (B : ℝ), CallsLE ε γ a K → (K : ℝ) * (T ε γ + 1) + 1 ≤ B →
      a.CostLE T B
  | .ret _, K, B, _, hB => by
      show 1 ≤ B
      have h1 := hT ε γ
      have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
  | .call lo hi ε' γ' k, K, B, ⟨h1, h2, h3, h4⟩, hB => by
      subst h2; subst h3
      intro v
      apply cost_of_calls T hT (k v) (K - 1) _ (h4 v)
      have : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
      rw [this]; nlinarith

/-- "good if all answers are accurate" -/
def GIA {N : ℕ} (W : Fin N → ℝ) : EstAlg α → (α → Prop) → Prop
  | .ret x, P => P x
  | .call lo hi ε' _ k, P => ∀ v, |v - intervalWeight W lo hi| < ε' → GIA W (k v) P

lemma pmf_compl (p : PMF ℝ) (s : Set ℝ) : p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  rw [← p.tsum_coe]
  apply tsum_congr
  intro x
  exact congrFun (Set.indicator_self_add_compl s p) x

lemma prob_main {N : ℕ} (W : Fin N → ℝ) (Est : EstOracle) (hE : IsEstOracle W Est)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (P : α → Prop) :
    ∀ (a : EstAlg α) (K : ℕ), CallsLE ε γ a K → GIA W a P →
      ENNReal.ofReal (1 - K * γ) ≤ (a.run Est).toOuterMeasure {x | P x}
  | .ret x, K, _, hG => by
      have hx : P x := hG
      show ENNReal.ofReal (1 - K * γ) ≤ (PMF.pure x).toOuterMeasure {x | P x}
      rw [PMF.toOuterMeasure_pure_apply, if_pos (show x ∈ {x | P x} from hx)]
      apply ENNReal.ofReal_le_one.mpr
      have : (0 : ℝ) ≤ K * γ := by positivity
      linarith
  | .call lo hi ε' γ' k, K, ⟨h1, h2, h3, h4⟩, hG => by
      subst h2; subst h3
      show ENNReal.ofReal (1 - K * γ') ≤
        ((Est lo hi ε' γ').bind (fun v => (k v).run Est)).toOuterMeasure {x | P x}
      rw [PMF.toOuterMeasure_bind_apply]
      set p := Est lo hi ε' γ' with hp
      set S : Set ℝ := {v | |v - intervalWeight W lo hi| < ε'} with hS
      have IH : ∀ v ∈ S, ENNReal.ofReal (1 - ((K - 1 : ℕ) : ℝ) * γ') ≤
          ((k v).run Est).toOuterMeasure {x | P x} :=
        fun v hv => prob_main W Est hE hε hγ P (k v) (K - 1) (h4 v) (hG v hv)
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
      rw [hcast] at IH
      -- the inaccurate set is small
      have hbad : p.toOuterMeasure Sᶜ ≤ ENNReal.ofReal γ' := by
        have := hE lo hi ε' γ' hε hγ
        have e : Sᶜ = {v | ε' ≤ |v - intervalWeight W lo hi|} := by
          ext v; simp [hS, not_lt]
        rw [e]; exact this
      have hgood : 1 - ENNReal.ofReal γ' ≤ p.toOuterMeasure S := by
        have := pmf_compl p S
        rw [tsub_le_iff_right]
        calc 1 = p.toOuterMeasure S + p.toOuterMeasure Sᶜ := this.symm
          _ ≤ p.toOuterMeasure S + ENNReal.ofReal γ' := add_le_add le_rfl hbad
      have hsum : ENNReal.ofReal (1 - ((K : ℝ) - 1) * γ') * p.toOuterMeasure S ≤
          ∑' v, p v * ((k v).run Est).toOuterMeasure {x | P x} := by
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro v
        by_cases hv : v ∈ S
        · rw [Set.indicator_of_mem hv, mul_comm]
          exact mul_le_mul' le_rfl (IH v hv)
        · rw [Set.indicator_of_notMem hv]; simp
      refine le_trans ?_ (le_trans (mul_le_mul' le_rfl hgood) hsum)
      by_cases hneg : 1 - (K : ℝ) * γ' ≤ 0
      · rw [ENNReal.ofReal_of_nonpos hneg]; exact zero_le
      · rw [not_le] at hneg
        have hK : (1 : ℝ) ≤ K := by exact_mod_cast h1
        have hg1 : γ' < 1 := by nlinarith
        have ha : 0 ≤ 1 - ((K : ℝ) - 1) * γ' := by nlinarith
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hγ.le, ← ENNReal.ofReal_mul ha]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hγ.le hγ.le)]

lemma prob_real {N : ℕ} (W : Fin N → ℝ) (Est : EstOracle) (hE : IsEstOracle W Est)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (P : α → Prop) (a : EstAlg α) (K : ℕ)
    (hC : CallsLE ε γ a K) (hG : GIA W a P) :
    1 - K * γ ≤ ((a.run Est).toOuterMeasure {x | P x}).toReal := by
  have h := prob_main W Est hE hε hγ P a K hC hG
  by_cases hneg : 1 - (K : ℝ) * γ ≤ 0
  · exact le_trans hneg ENNReal.toReal_nonneg
  · rw [not_le] at hneg
    have hfin : (a.run Est).toOuterMeasure {x | P x} ≠ ⊤ := by
      rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_coe_indicator_ne_top _ _
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h

end P106

namespace P106

attribute [local instance] Classical.propDecidable

/-- the `s`-th dyadic interval of level `ℓ` (1-based endpoints) -/
def intv (L ℓ s : ℕ) : ℕ × ℕ := (s * 2 ^ (L - ℓ) + 1, (s + 1) * 2 ^ (L - ℓ))

/-- query the intervals `qs` one after another and pass the list of estimates on -/
noncomputable def estList {α : Type} (τ γ : ℝ) : List (ℕ × ℕ) → (List ℝ → EstAlg α) → EstAlg α
  | [], k => k []
  | q :: rest, k => .call q.1 q.2 (τ / 4) γ (fun v => estList τ γ rest (fun vs => k (v :: vs)))

/-- the two children of every candidate -/
def children (cs : List ℕ) : List ℕ := cs.flatMap (fun s => [2 * s, 2 * s + 1])

/-- the children whose estimate is at least `3τ/4`, at most `B` of them -/
noncomputable def keep (τ : ℝ) (B : ℕ) (ch : List ℕ) (vs : List ℝ) : List ℕ :=
  (((ch.zip vs).filter (fun p => decide (3 * τ / 4 ≤ p.2))).map Prod.fst).take B

/-- the output: the first candidate that is a genuine index -/
def outOf (N : ℕ) (cs : List ℕ) : Option (Fin N) :=
  (cs.filterMap (fun s => if h : s < N then some ⟨s, h⟩ else none)).head?

/-- the level-by-level search -/
noncomputable def levels (N : ℕ) (τ γ : ℝ) (B L : ℕ) : ℕ → ℕ → List ℕ → EstAlg (Option (Fin N))
  | 0, _, cs => .ret (outOf N cs)
  | r + 1, ℓ, cs => estList τ γ ((children cs).map (intv L (ℓ + 1)))
      (fun vs => levels N τ γ B L r (ℓ + 1) (keep τ B (children cs) vs))

lemma estList_calls {α : Type} (τ γ : ℝ) (K' : ℕ) :
    ∀ (qs : List (ℕ × ℕ)) (k : List ℝ → EstAlg α), (∀ vs, CallsLE (τ / 4) γ (k vs) K') →
      CallsLE (τ / 4) γ (estList τ γ qs k) (qs.length + K')
  | [], k, hk => by simpa [estList] using hk []
  | q :: rest, k, hk => by
      refine ⟨by simp only [List.length_cons]; omega, rfl, rfl, fun v => ?_⟩
      have := estList_calls τ γ K' rest (fun vs => k (v :: vs)) (fun vs => hk _)
      simpa [List.length_cons, show rest.length + 1 + K' - 1 = rest.length + K' by omega] using this

lemma estList_gia {α : Type} {N : ℕ} (W : Fin N → ℝ) (τ γ : ℝ) (P : α → Prop) :
    ∀ (qs : List (ℕ × ℕ)) (k : List ℝ → EstAlg α),
      (∀ vs, List.Forall₂ (fun q v => |v - intervalWeight W q.1 q.2| < τ / 4) qs vs →
        GIA W (k vs) P) → GIA W (estList τ γ qs k) P
  | [], k, hk => by simpa [estList] using hk [] List.Forall₂.nil
  | q :: rest, k, hk => by
      intro v hv
      exact estList_gia W τ γ P rest (fun vs => k (v :: vs))
        (fun vs hvs => hk (v :: vs) (List.Forall₂.cons hv hvs))

lemma length_children (cs : List ℕ) : (children cs).length = 2 * cs.length := by
  induction cs with
  | nil => simp [children]
  | cons a l ih =>
    simp only [children, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; simp; ring

lemma levels_calls (N : ℕ) (τ γ : ℝ) (B L : ℕ) :
    ∀ (r ℓ : ℕ) (cs : List ℕ), cs.length ≤ B →
      CallsLE (τ / 4) γ (levels N τ γ B L r ℓ cs) (2 * B * r)
  | 0, ℓ, cs, h => trivial
  | r + 1, ℓ, cs, h => by
      show CallsLE (τ / 4) γ (estList τ γ ((children cs).map (intv L (ℓ + 1)))
        (fun vs => levels N τ γ B L r (ℓ + 1) (keep τ B (children cs) vs))) (2 * B * (r + 1))
      apply CallsLE.mono _ ((((children cs).map (intv L (ℓ + 1))).length) + 2 * B * r)
      · rw [List.length_map, length_children]; nlinarith
      · apply estList_calls
        intro vs
        apply levels_calls N τ γ B L r (ℓ + 1)
        unfold keep
        exact List.length_take_le _ _

end P106

namespace P106

attribute [local instance] Classical.propDecidable

variable {N : ℕ}

/-- the weight of the `s`-th dyadic interval of level `ℓ` -/
noncomputable def IW (W : Fin N → ℝ) (L ℓ s : ℕ) : ℝ := intervalWeight W (intv L ℓ s).1 (intv L ℓ s).2

lemma div_eq_iff' (j s m : ℕ) (hm : 0 < m) : j / m = s ↔ s * m + 1 ≤ j + 1 ∧ j + 1 ≤ (s + 1) * m := by
  constructor
  · rintro rfl
    constructor
    · have := Nat.div_mul_le_self j m; omega
    · have := Nat.lt_succ_iff.mpr (le_refl (j / m))
      have h2 : j < (j / m + 1) * m := by
        rw [← Nat.div_lt_iff_lt_mul hm]; omega
      omega
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · have : j < (s + 1) * m := by omega
      have := (Nat.div_lt_iff_lt_mul hm).mpr this
      omega
    · exact (Nat.le_div_iff_mul_le hm).mpr (by omega)

lemma IW_eq (W : Fin N → ℝ) (L ℓ s : ℕ) :
    IW W L ℓ s = ∑ j ∈ Finset.univ.filter (fun j : Fin N => (j : ℕ) / 2 ^ (L - ℓ) = s), W j := by
  unfold IW intervalWeight intv
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [div_eq_iff' _ _ _ (by positivity)]

lemma IW_ge (W : Fin N → ℝ) (hW0 : ∀ j, 0 ≤ W j) (L ℓ : ℕ) (i : Fin N) :
    W i ≤ IW W L ℓ ((i : ℕ) / 2 ^ (L - ℓ)) := by
  rw [IW_eq]
  apply Finset.single_le_sum (f := W) (fun j _ => hW0 j)
  simp

lemma IW_nonneg (W : Fin N → ℝ) (hW0 : ∀ j, 0 ≤ W j) (L ℓ s : ℕ) : 0 ≤ IW W L ℓ s := by
  rw [IW_eq]; exact Finset.sum_nonneg (fun j _ => hW0 j)

lemma IW_sum_le (W : Fin N → ℝ) (hW0 : ∀ j, 0 ≤ W j) (L ℓ : ℕ) (S : Finset ℕ) :
    ∑ s ∈ S, IW W L ℓ s ≤ ∑ j, W j := by
  simp only [IW_eq, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_refl _
  · exact hW0 j

lemma IW_top (W : Fin N → ℝ) (L s : ℕ) :
    IW W L L s = if h : s < N then W ⟨s, h⟩ else 0 := by
  rw [IW_eq]
  simp only [Nat.sub_self, pow_zero, Nat.div_one]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨s, h⟩]
    · intro b hb hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact absurd (Fin.ext hb) hne
    · intro hn; simp at hn
  · apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact absurd (hj ▸ j.isLt) h

lemma count_le (W : Fin N → ℝ) (hW0 : ∀ j, 0 ≤ W j) (M τ : ℝ) (hM : ∑ j, W j ≤ M) (hτ : 0 < τ)
    (L ℓ : ℕ) (F : Finset ℕ) (hF : ∀ s ∈ F, τ / 2 < IW W L ℓ s) : F.card ≤ ⌊2 * M / τ⌋₊ := by
  rcases F.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · apply Nat.le_floor
    have h1 : ∑ s ∈ F, τ / 2 < ∑ s ∈ F, IW W L ℓ s := Finset.sum_lt_sum_of_nonempty h hF
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := IW_sum_le W hW0 L ℓ F
    rw [le_div_iff₀ hτ]
    linarith

end P106

namespace P106

attribute [local instance] Classical.propDecidable

variable {N : ℕ}

/-- the search invariant at level `ℓ` -/
def Inv (W : Fin N → ℝ) (τ : ℝ) (B L ℓ : ℕ) (cs : List ℕ) : Prop :=
  cs.Nodup ∧ cs.length ≤ B ∧ (1 ≤ ℓ → ∀ s ∈ cs, τ / 2 < IW W L ℓ s) ∧
    (∀ i : Fin N, τ ≤ W i → (i : ℕ) / 2 ^ (L - ℓ) ∈ cs)

lemma nodup_children (cs : List ℕ) (h : cs.Nodup) : (children cs).Nodup := by
  unfold children
  rw [List.nodup_flatMap]
  constructor
  · intro s _
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · refine List.Pairwise.imp_of_mem ?_ h
    intro a b ha hb hab
    simp only [Function.onFun, List.disjoint_cons_left, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, List.disjoint_nil_left, and_true]
    omega

lemma mem_children (s s' : ℕ) (cs : List ℕ) (hs : s ∈ cs) (h : s' / 2 = s) : s' ∈ children cs := by
  unfold children
  rw [List.mem_flatMap]
  refine ⟨s, hs, ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  omega

lemma step (W : Fin N → ℝ) (hW0 : ∀ j, 0 ≤ W j) (M τ : ℝ) (hM : ∑ j, W j ≤ M) (hτ : 0 < τ)
    (B L ℓ : ℕ) (hB : ⌊2 * M / τ⌋₊ ≤ B) (hℓ : ℓ < L) (cs : List ℕ) (hI : Inv W τ B L ℓ cs)
    (vs : List ℝ)
    (hacc : List.Forall₂ (fun q v => |v - intervalWeight W q.1 q.2| < τ / 4)
      ((children cs).map (intv L (ℓ + 1))) vs) :
    Inv W τ B L (ℓ + 1) (keep τ B (children cs) vs) := by
  obtain ⟨hnd, hlen, hgt, hheavy⟩ := hI
  set ch := children cs with hch
  rw [List.forall₂_map_left_iff] at hacc
  have hzip := (List.forall₂_iff_zip.mp hacc)
  obtain ⟨hl, hz⟩ := hzip
  set FL := ((ch.zip vs).filter (fun p => decide (3 * τ / 4 ≤ p.2))).map Prod.fst with hFL
  have hsub : FL.Sublist ch := by
    have h1 : FL.Sublist ((ch.zip vs).map Prod.fst) := (List.filter_sublist).map _
    rwa [List.map_fst_zip (le_of_eq hl)] at h1
  have hndF : FL.Nodup := hsub.nodup (nodup_children cs hnd)
  have hbig : ∀ s ∈ FL, τ / 2 < IW W L (ℓ + 1) s := by
    intro s hs
    rw [hFL, List.mem_map] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    rw [List.mem_filter] at hp
    obtain ⟨hpz, hpd⟩ := hp
    have h1 := hz hpz
    have h2 : 3 * τ / 4 ≤ p.2 := of_decide_eq_true hpd
    unfold IW
    rw [abs_lt] at h1
    linarith [h1.1]
  have hFLlen : FL.length ≤ B := by
    rw [← List.toFinset_card_of_nodup hndF]
    refine le_trans ?_ hB
    apply count_le W hW0 M τ hM hτ L (ℓ + 1)
    intro s hs
    exact hbig s (List.mem_toFinset.mp hs)
  have hkeep : keep τ B ch vs = FL := by
    unfold keep
    exact List.take_of_length_le hFLlen
  rw [hkeep]
  refine ⟨hndF, hFLlen, fun _ => hbig, ?_⟩
  intro i hi
  have hs := hheavy i hi
  set s' := (i : ℕ) / 2 ^ (L - (ℓ + 1)) with hs'
  have hdiv : s' / 2 = (i : ℕ) / 2 ^ (L - ℓ) := by
    rw [hs', Nat.div_div_eq_div_mul, ← pow_succ]
    congr 2
    omega
  have hmem : s' ∈ ch := mem_children _ _ cs hs hdiv
  obtain ⟨n, hn, hnv⟩ := List.getElem_of_mem hmem
  have hn' : n < vs.length := by omega
  have hpz : (s', vs[n]) ∈ ch.zip vs := by
    have hlt : n < (ch.zip vs).length := by simp [List.length_zip]; omega
    have := List.getElem_mem hlt
    rw [List.getElem_zip] at this
    rwa [hnv] at this
  have hacc' := hz hpz
  have hge := IW_ge W hW0 L (ℓ + 1) i
  rw [← hs'] at hge
  unfold IW at hge
  rw [abs_lt] at hacc'
  rw [hFL, List.mem_map]
  refine ⟨(s', vs[n]), ?_, rfl⟩
  rw [List.mem_filter]
  refine ⟨hpz, decide_eq_true ?_⟩
  simp only
  linarith [hacc'.1]

/-- the output predicate -/
def Pgood (W : Fin N → ℝ) (τ : ℝ) (o : Option (Fin N)) : Prop :=
  ((∃ i, τ ≤ W i) → ∃ i, o = some i ∧ τ / 2 ≤ W i) ∧ ((∀ i, W i < τ / 2) → o = none)

lemma mem_fm (cs : List ℕ) (x : Fin N) :
    x ∈ cs.filterMap (fun s => if h : s < N then some (⟨s, h⟩ : Fin N) else none) ↔ (x : ℕ) ∈ cs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hsx⟩
    by_cases h : s < N
    · rw [dif_pos h, Option.some.injEq] at hsx
      rw [← hsx]; exact hs
    · rw [dif_neg h] at hsx; exact absurd hsx (by simp)
  · intro hx
    exact ⟨x, hx, by rw [dif_pos x.isLt]⟩

lemma final (W : Fin N → ℝ) (τ : ℝ) (hτ : 0 < τ) (B L : ℕ) (hL : 1 ≤ L) (cs : List ℕ)
    (hI : Inv W τ B L L cs) : Pgood W τ (outOf N cs) := by
  obtain ⟨-, -, hgt, hheavy⟩ := hI
  have hgt' := hgt hL
  have key : ∀ x : Fin N, x ∈ cs.filterMap (fun s => if h : s < N then some (⟨s, h⟩ : Fin N) else none) →
      τ / 2 < W x := by
    intro x hx
    have := hgt' x ((mem_fm cs x).mp hx)
    rw [IW_top, dif_pos x.isLt] at this
    exact this
  unfold outOf
  generalize hl : cs.filterMap (fun s => if h : s < N then some (⟨s, h⟩ : Fin N) else none) = l
  rw [hl] at key
  have hmemL : ∀ x : Fin N, x ∈ l ↔ (x : ℕ) ∈ cs := by
    intro x; rw [← hl]; exact mem_fm cs x
  constructor
  · rintro ⟨i, hi⟩
    have hmem := hheavy i hi
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at hmem
    have hil : i ∈ l := (hmemL i).mpr hmem
    obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hil)
    rw [hx]
    refine ⟨x, rfl, ?_⟩
    have hxl : x ∈ l := by rw [hx]; simp
    exact le_of_lt (key x hxl)
  · intro hall
    have : l = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      have h1 := key x hx
      have h2 := hall x
      linarith
    rw [this]; rfl

lemma levels_gia (W : Fin N → ℝ) (hW0 : ∀ j, 0 ≤ W j) (M τ γ : ℝ) (hM : ∑ j, W j ≤ M)
    (hτ : 0 < τ) (B L : ℕ) (hB : ⌊2 * M / τ⌋₊ ≤ B) (hL : 1 ≤ L) :
    ∀ (r ℓ : ℕ) (cs : List ℕ), ℓ + r = L → Inv W τ B L ℓ cs →
      GIA W (levels N τ γ B L r ℓ cs) (Pgood W τ)
  | 0, ℓ, cs, h, hI => by
      have hℓ : ℓ = L := by omega
      subst hℓ
      exact final W τ hτ B ℓ hL cs hI
  | r + 1, ℓ, cs, h, hI => by
      show GIA W (estList τ γ ((children cs).map (intv L (ℓ + 1)))
        (fun vs => levels N τ γ B L r (ℓ + 1) (keep τ B (children cs) vs))) (Pgood W τ)
      apply estList_gia
      intro vs hvs
      exact levels_gia W hW0 M τ γ hM hτ B L hB hL r (ℓ + 1) _ (by omega)
        (step W hW0 M τ hM hτ B L ℓ hB (by omega) cs hI vs hvs)

end P106

namespace P106

lemma natlog_le (N : ℕ) : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h1
    have h3 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2
    have h4 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h5 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith

end P106

open P106 in
theorem solution : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (M τ δ : ℝ), 0 ≤ M → 0 < τ → 0 < δ →
    ∃ Alg : EstAlg (Option (Fin N)),
      (∀ T : ℝ → ℝ → ℝ, (∀ ε γ, 0 ≤ T ε γ) →
        Alg.CostLE T (C * (1 + M + 1 / τ + Real.log N +
          T (τ / 4) (c * δ * τ / ((1 + M) * (1 + Real.log N)))) ^ C)) ∧
      ∀ W : Fin N → ℝ, (∀ j, 0 ≤ W j ∧ W j ≤ 1) → ∑ j, W j ≤ M → ∀ Est : EstOracle, IsEstOracle W Est →
        ((∃ i, τ ≤ W i) →
          1 - δ ≤ ((Alg.run Est).toOuterMeasure {o | ∃ i, o = some i ∧ τ / 2 ≤ W i}).toReal) ∧
        ((∀ i, W i < τ / 2) → 1 - δ ≤ ((Alg.run Est) none).toReal) := by
  refine ⟨1 / 8, 5, by norm_num, by norm_num, ?_⟩
  intro N M τ δ hM0 hτ hδ
  set γ₀ : ℝ := 1 / 8 * δ * τ / ((1 + M) * (1 + Real.log N)) with hγ₀
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hγpos : 0 < γ₀ := by rw [hγ₀]; positivity
  -- a common bound for the cost
  have hX : ∀ T : ℝ → ℝ → ℝ, (∀ ε γ, 0 ≤ T ε γ) →
      1 ≤ 1 + M + 1 / τ + Real.log N + T (τ / 4) γ₀ := by
    intro T hT
    have := hT (τ / 4) γ₀
    have : 0 < 1 / τ := by positivity
    linarith
  by_cases hτ2 : 2 < τ
  · -- trivial algorithm
    refine ⟨.ret none, ?_, ?_⟩
    · intro T hT
      show (1 : ℝ) ≤ 5 * (1 + M + 1 / τ + Real.log N + T (τ / 4) γ₀) ^ (5 : ℝ)
      have h1 := hX T hT
      have h2 : (1 : ℝ) ≤ (1 + M + 1 / τ + Real.log N + T (τ / 4) γ₀) ^ (5 : ℝ) :=
        Real.one_le_rpow h1 (by norm_num)
      linarith
    · intro W hW hWM Est hE
      constructor
      · rintro ⟨i, hi⟩
        have := (hW i).2
        linarith
      · intro _
        show 1 - δ ≤ ((PMF.pure none : PMF (Option (Fin N))) none).toReal
        rw [PMF.pure_apply, if_pos rfl]
        simp; linarith
  · rw [not_lt] at hτ2
    set L : ℕ := Nat.log 2 N + 1 with hL
    set B : ℕ := ⌊2 * M / τ⌋₊ + 1 with hB
    refine ⟨levels N τ γ₀ B L L 0 [0], ?_, ?_⟩
    · intro T hT
      have hcalls := levels_calls N τ γ₀ B L L 0 [0] (by simp [hB])
      apply cost_of_calls T hT _ _ _ hcalls
      set X := 1 + M + 1 / τ + Real.log N + T (τ / 4) γ₀ with hXdef
      have hX1 := hX T hT
      have hBX : (B : ℝ) ≤ X ^ 2 := by
        have h1 : (B : ℝ) ≤ 2 * M / τ + 1 := by
          rw [hB]; push_cast
          have := Nat.floor_le (show 0 ≤ 2 * M / τ by positivity)
          linarith
        have h2 : 2 * M / τ = 2 * M * (1 / τ) := by ring
        have h3 : 0 < 1 / τ := by positivity
        have h4 := hT (τ / 4) γ₀
        rw [hXdef]
        nlinarith [mul_nonneg hM0 h3.le]
      have hLX : (L : ℝ) ≤ 2 * X := by
        rw [hL]; push_cast
        have := natlog_le N
        have h4 := hT (τ / 4) γ₀
        have h3 : 0 < 1 / τ := by positivity
        rw [hXdef]; linarith
      have hT1 : T (τ / 4) γ₀ + 1 ≤ X := by
        have h3 : 0 < 1 / τ := by positivity
        rw [hXdef]; linarith
      have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have hT0 : 0 ≤ T (τ / 4) γ₀ + 1 := by have := hT (τ / 4) γ₀; linarith
      have hrp : X ^ (5 : ℝ) = X ^ (5 : ℕ) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrp]
      push_cast
      have e1 : (2 * B * L : ℝ) ≤ 2 * X ^ 2 * (2 * X) := by
        have := mul_le_mul hBX hLX hL0 (by positivity)
        nlinarith
      have e2 : (2 * B * L : ℝ) * (T (τ / 4) γ₀ + 1) ≤ 2 * X ^ 2 * (2 * X) * X :=
        mul_le_mul e1 hT1 hT0 (by positivity)
      have hX1' : 1 ≤ X := by rw [hXdef]; exact hX1
      have e3 : 2 * X ^ 2 * (2 * X) * X = 4 * X ^ 4 := by ring
      have e4 : X ^ 4 ≤ X ^ 5 := pow_le_pow_right₀ hX1' (by norm_num)
      have e5 : 1 ≤ X ^ 4 := one_le_pow₀ hX1'
      nlinarith
    · intro W hW hWM Est hE
      have hW0 : ∀ j, 0 ≤ W j := fun j => (hW j).1
      have hcalls := levels_calls N τ γ₀ B L L 0 [0] (by simp [hB])
      have hInv : Inv W τ B L 0 [0] := by
        refine ⟨by simp, by simp [hB], fun h => absurd h (by norm_num), ?_⟩
        intro i _
        have hlt : (i : ℕ) < 2 ^ (L - 0) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
          rw [Nat.sub_zero, hL]
          exact lt_trans i.isLt this
        rw [Nat.div_eq_of_lt hlt]; simp
      have hgia := levels_gia W hW0 M τ γ₀ hWM hτ B L (by rw [hB]; omega) (by rw [hL]; omega)
        L 0 [0] (by omega) hInv
      have hprob := prob_real W Est hE (by positivity : 0 < τ / 4) hγpos (Pgood W τ) _ _ hcalls hgia
      -- the failure probability is at most δ
      have hKγ : ((2 * B * L : ℕ) : ℝ) * γ₀ ≤ δ := by
        push_cast
        have h1 : (B : ℝ) ≤ 2 * (1 + M) / τ := by
          rw [hB]; push_cast
          have := Nat.floor_le (show 0 ≤ 2 * M / τ by positivity)
          rw [le_div_iff₀ hτ]
          have h5 : (2 * M / τ) * τ = 2 * M := by field_simp
          nlinarith
        have h2 : (L : ℝ) ≤ 2 * (1 + Real.log N) := by
          rw [hL]; push_cast
          have := natlog_le N
          linarith
        have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        have h3 : (2 * B * L : ℝ) ≤ 2 * (2 * (1 + M) / τ) * (2 * (1 + Real.log N)) := by
          have := mul_le_mul h1 h2 hL0 (by positivity)
          nlinarith
        have h4 : 2 * (2 * (1 + M) / τ) * (2 * (1 + Real.log N)) * γ₀ = δ := by
          rw [hγ₀]; field_simp; ring
        calc (2 * B * L : ℝ) * γ₀ ≤ 2 * (2 * (1 + M) / τ) * (2 * (1 + Real.log N)) * γ₀ :=
              mul_le_mul_of_nonneg_right h3 hγpos.le
          _ = δ := h4
      have hmain : 1 - δ ≤ ((PMF.toOuterMeasure (EstAlg.run Est (levels N τ γ₀ B L L 0 [0])))
          {x | Pgood W τ x}).toReal := by linarith
      have hfin : ∀ s : Set (Option (Fin N)),
          (EstAlg.run Est (levels N τ γ₀ B L L 0 [0])).toOuterMeasure s ≠ ⊤ := by
        intro s; rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_coe_indicator_ne_top _ _
      constructor
      · intro hex
        refine le_trans hmain ?_
        apply ENNReal.toReal_mono (hfin _)
        apply PMF.toOuterMeasure_mono
        intro o ho
        have hP : Pgood W τ o := ho.1
        exact hP.1 hex
      · intro hall
        refine le_trans hmain ?_
        rw [← PMF.toOuterMeasure_apply_singleton]
        apply ENNReal.toReal_mono (hfin _)
        apply PMF.toOuterMeasure_mono
        intro o ho
        have hP : Pgood W τ o := ho.1
        exact Set.mem_singleton_iff.mpr (hP.2 hall)
