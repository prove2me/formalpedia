-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.negativity_above_tree_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:21:17.834358+00:00
-- url     : https://prove2.me/submissions/552aeb1b-5eda-4d35-9fd5-da73b4127b81

import Definitions.hex_b3.hex_41.Def_SharpPauliEntanglement_Exact_TreeHamiltonian
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SPE_TW
open SharpPauliEntanglement.Exact
def edgeCount {b : ℕ} (U : Finset (List (Fin b))) : ℕ :=
  (U.filter (fun p => p ≠ [] ∧ p.dropLast ∈ U)).card
def treePoly (b h : ℕ) (s : ℝ) : ℝ :=
  ∑ U ∈ (completeTreeVertices b h).powerset, (-1 : ℝ) ^ (U.card + edgeCount U) * s ^ U.card
end SPE_TW

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SPE_TW
open SharpPauliEntanglement.Exact
theorem TN_mem_ctv {b h : ℕ} (p : List (Fin b)) :
    p ∈ completeTreeVertices b h ↔ p.length ≤ h := by
  unfold completeTreeVertices
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    simp only [List.length_ofFn]
    omega
  · intro hp
    exact ⟨p.length, by omega, p.get, List.ofFn_get p⟩
def TN_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) : Finset (List (Fin b)) :=
  Finset.univ.biUnion (fun a => (f a).image (List.cons a))
theorem TN_mem_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) (p : List (Fin b)) :
    p ∈ TN_emb f ↔ ∃ a q, q ∈ f a ∧ a :: q = p := by
  unfold TN_emb
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
theorem TN_cons_mem_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) (a : Fin b)
    (q : List (Fin b)) : a :: q ∈ TN_emb f ↔ q ∈ f a := by
  rw [TN_mem_emb]
  constructor
  · rintro ⟨a', q', hq', he⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hq'
  · intro hq
    exact ⟨a, q, hq, rfl⟩
theorem TN_nil_not_mem_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) :
    ([] : List (Fin b)) ∉ TN_emb f := by
  rw [TN_mem_emb]
  rintro ⟨a, q, -, he⟩
  exact List.cons_ne_nil a q he
theorem TN_ctv_succ (b h : ℕ) :
    completeTreeVertices b (h + 1) =
      insert [] (TN_emb (fun _ => completeTreeVertices b h)) := by
  ext p
  rw [Finset.mem_insert, TN_mem_ctv]
  cases p with
  | nil => simp
  | cons a q =>
    rw [TN_cons_mem_emb, TN_mem_ctv]
    simp
def TN_eps {b : ℕ} (c : Bool) (U : Finset (List (Fin b))) (p : List (Fin b)) : ℝ :=
  if (p ≠ [] ∧ p.dropLast ∈ U) ∨ (p = [] ∧ c = true) then -1 else 1
def TN_wt {b : ℕ} (s : ℝ) (c : Bool) (U : Finset (List (Fin b))) : ℝ :=
  ∏ p ∈ U, (-s * TN_eps c U p)
def TN_P (b h : ℕ) (s : ℝ) (c : Bool) : ℝ :=
  ∑ U ∈ (completeTreeVertices b h).powerset, TN_wt s c U
theorem TN_treePoly_eq (b h : ℕ) (s : ℝ) : treePoly b h s = TN_P b h s false := by
  unfold treePoly TN_P
  refine Finset.sum_congr rfl (fun U _ => ?_)
  unfold TN_wt TN_eps edgeCount
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, neg_pow, pow_add]
  simp only [Bool.false_eq_true, and_false, or_false]
  ring
theorem TN_P_zero (b : ℕ) (s : ℝ) (c : Bool) :
    TN_P b 0 s c = 1 + (-s * (if c then -1 else 1)) := by
  have hT : completeTreeVertices b 0 = {[]} := by
    ext p
    rw [TN_mem_ctv, Finset.mem_singleton]
    simp [List.length_eq_zero_iff]
  unfold TN_P
  rw [hT, show ({[]} : Finset (List (Fin b))) = insert [] ∅ from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty _)]
  unfold TN_wt TN_eps
  simp
theorem TN_prod_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) (F : List (Fin b) → ℝ) :
    ∏ p ∈ TN_emb f, F p = ∏ a, ∏ q ∈ f a, F (a :: q) := by
  unfold TN_emb
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [Finset.prod_image (fun x _ y _ h => List.cons_injective h)]
  · intro a _ a' _ haa'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image] at hp hp'
    obtain ⟨q, -, rfl⟩ := hp
    obtain ⟨q', -, he⟩ := hp'
    simp only [List.cons.injEq] at he
    exact haa' he.1.symm
theorem TN_wt_emb {b : ℕ} (s : ℝ) (c : Bool) (f : Fin b → Finset (List (Fin b))) :
    TN_wt s c (TN_emb f) = ∏ a, TN_wt s false (f a) := by
  unfold TN_wt
  rw [TN_prod_emb]
  refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun q _ => ?_))
  congr 1
  unfold TN_eps
  by_cases hq : q = []
  · subst hq
    simp [TN_nil_not_mem_emb]
  · simp only [List.dropLast_cons_of_ne_nil hq, TN_cons_mem_emb]
    simp [hq]
theorem TN_wt_insert_emb {b : ℕ} (s : ℝ) (c : Bool) (f : Fin b → Finset (List (Fin b))) :
    TN_wt s c (insert [] (TN_emb f)) =
      (-s * (if c then -1 else 1)) * ∏ a, TN_wt s true (f a) := by
  unfold TN_wt
  rw [Finset.prod_insert (TN_nil_not_mem_emb f)]
  congr 1
  · unfold TN_eps
    cases c <;> simp
  · rw [TN_prod_emb]
    refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun q _ => ?_))
    congr 1
    unfold TN_eps
    by_cases hq : q = []
    · subst hq
      simp
    · simp only [List.dropLast_cons_of_ne_nil hq, Finset.mem_insert, TN_cons_mem_emb]
      simp [hq]
theorem TN_sum_emb {b : ℕ} (T : Finset (List (Fin b))) (g : Finset (List (Fin b)) → ℝ) :
    ∑ U ∈ (TN_emb (fun _ => T)).powerset, g U =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin b => T.powerset), g (TN_emb f) := by
  refine Finset.sum_nbij' (fun U => fun a => T.filter (fun q => a :: q ∈ U)) TN_emb
    ?_ ?_ ?_ ?_ ?_
  · intro U _
    simp only [Fintype.mem_piFinset, Finset.mem_powerset]
    intro a
    exact Finset.filter_subset _ _
  · intro f hf
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hf ⊢
    intro p hp
    rw [TN_mem_emb] at hp ⊢
    obtain ⟨a, q, hq, rfl⟩ := hp
    exact ⟨a, q, hf a hq, rfl⟩
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    ext p
    rw [TN_mem_emb]
    constructor
    · rintro ⟨a, q, hq, rfl⟩
      exact (Finset.mem_filter.1 hq).2
    · intro hp
      have := hU hp
      rw [TN_mem_emb] at this
      obtain ⟨a, q, hq, rfl⟩ := this
      exact ⟨a, q, Finset.mem_filter.2 ⟨hq, hp⟩, rfl⟩
  · intro f hf
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hf
    funext a
    ext q
    rw [Finset.mem_filter, TN_cons_mem_emb]
    exact ⟨fun h => h.2, fun h => ⟨hf a h, h⟩⟩
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    congr 1
    ext p
    rw [TN_mem_emb]
    constructor
    · intro hp
      have := hU hp
      rw [TN_mem_emb] at this
      obtain ⟨a, q, hq, rfl⟩ := this
      exact ⟨a, q, Finset.mem_filter.2 ⟨hq, hp⟩, rfl⟩
    · rintro ⟨a, q, hq, rfl⟩
      exact (Finset.mem_filter.1 hq).2
theorem TN_P_succ (b h : ℕ) (s : ℝ) (c : Bool) :
    TN_P b (h + 1) s c =
      TN_P b h s false ^ b + (-s * (if c then -1 else 1)) * TN_P b h s true ^ b := by
  unfold TN_P
  rw [TN_ctv_succ, Finset.sum_powerset_insert (TN_nil_not_mem_emb _)]
  rw [TN_sum_emb, TN_sum_emb]
  simp only [TN_wt_emb, TN_wt_insert_emb]
  rw [← Finset.mul_sum, Finset.sum_prod_piFinset, Finset.sum_prod_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem TN_x_facts (b : ℕ) (hb : 1 ≤ b) :
    criticalX (b + 1) = Real.sqrt ((b : ℝ) ^ 2 + 1) - b ∧ 0 < criticalX (b + 1) ∧
      criticalX (b + 1) < 1 ∧ criticalX (b + 1) ^ 2 + 2 * b * criticalX (b + 1) = 1 := by
  have hx : criticalX (b + 1) = Real.sqrt ((b : ℝ) ^ 2 + 1) - b := by
    unfold criticalX
    simp
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hS : Real.sqrt ((b : ℝ) ^ 2 + 1) ^ 2 = (b : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hSpos : 0 ≤ Real.sqrt ((b : ℝ) ^ 2 + 1) := Real.sqrt_nonneg _
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [hx]
    nlinarith
  · rw [hx]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    by_contra hc
    push Not at hc
    have h2 : (b : ℝ) + 1 ≤ Real.sqrt ((b : ℝ) ^ 2 + 1) := by linarith
    have := mul_le_mul h2 h2 (by positivity) hSpos
    nlinarith
  · rw [hx]
    nlinarith
theorem TN_phi_le (b : ℕ) (hb : 1 ≤ b) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ b * (1 - r) ≤ criticalT (b + 1) * (1 + r) := by
  obtain ⟨-, hx0, hx1, hquad⟩ := TN_x_facts b hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  set x := criticalX (b + 1) with hxdef
  set rs := (1 - x) / (1 + x) with hrs
  have hrs0 : 0 < rs := div_pos (by linarith) (by linarith)
  have hrs1 : rs < 1 := by rw [hrs, div_lt_one (by linarith)]; linarith
  have hT : criticalT (b + 1) = x * rs ^ b := by
    unfold criticalT
    rw [Nat.add_sub_cancel]
  have hratio : (1 - rs) / (1 + rs) = x := by
    rw [hrs]
    field_simp
    ring
  have hstar : (b : ℝ) * rs ^ 2 + 2 * rs = b := by
    rw [hrs]
    field_simp
    linear_combination (-2 : ℝ) * hquad
  have hTpos : 0 ≤ criticalT (b + 1) := by rw [hT]; positivity
  rcases eq_or_lt_of_le hr0 with h0 | hr0'
  · subst h0
    rw [zero_pow (by omega)]
    nlinarith
  rcases eq_or_lt_of_le hr1 with h1 | hr1'
  · subst h1
    nlinarith
  let L : ℝ → ℝ := fun y => (b : ℝ) * Real.log y + Real.log (1 - y) - Real.log (1 + y)
  let L' : ℝ → ℝ := fun y => (b : ℝ) * y⁻¹ + (-1) / (1 - y) - 1 / (1 + y)
  have hder : ∀ y, 0 < y → y < 1 → HasDerivAt L (L' y) y := by
    intro y hy0 hy1
    have h1 := (Real.hasDerivAt_log hy0.ne').const_mul (b : ℝ)
    have h2 := ((hasDerivAt_id y).const_sub (1 : ℝ)).log (by simp; linarith)
    have h3 := ((hasDerivAt_id y).const_add (1 : ℝ)).log (by simp; linarith)
    have := (h1.add h2).sub h3
    have e : L' y = (b : ℝ) * y⁻¹ + -1 / (1 - id y) - 1 / (1 + id y) := by simp [L']
    rw [e]
    exact this
  have hexp : ∀ y, 0 < y → y < 1 → Real.exp (L y) = y ^ b * (1 - y) / (1 + y) := by
    intro y hy0 hy1
    simp only [L]
    rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_log hy0,
      Real.exp_log (by linarith), Real.exp_log (by linarith)]
  have hL'form : ∀ y, 0 < y → y < 1 →
      L' y = ((b : ℝ) * (1 - y ^ 2) - 2 * y) / (y * ((1 - y) * (1 + y))) := by
    intro y hy0 hy1
    have : 1 - y ≠ 0 := by linarith
    have : 1 + y ≠ 0 := by linarith
    simp only [L']
    field_simp
    ring
  have hcont : ∀ y, 0 < y → y < 1 → ContinuousAt L y := fun y h0 h1 => (hder y h0 h1).continuousAt
  have hLle : L r ≤ L rs := by
    rcases le_total r rs with hle | hle
    · have hmono : MonotoneOn L (Set.Ioc 0 rs) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 rs) ?_ ?_ ?_ (f' := L')
        · intro y hy
          exact (hcont y hy.1 (lt_of_le_of_lt hy.2 hrs1)).continuousWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          exact (hder y hy.1 (hy.2.trans hrs1)).hasDerivWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          rw [hL'form y hy.1 (hy.2.trans hrs1)]
          have hy1 : y < 1 := hy.2.trans hrs1
          apply div_nonneg
          · have hsq : y ^ 2 ≤ rs ^ 2 := by nlinarith [hy.1, hy.2]
            have := mul_le_mul_of_nonneg_left hsq hb0
            nlinarith [hy.1, hy.2]
          · have : 0 < 1 - y := by linarith
            have : 0 < y := hy.1
            positivity
      exact hmono ⟨hr0', hle⟩ ⟨hrs0, le_rfl⟩ hle
    · have hanti : AntitoneOn L (Set.Ico rs 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico rs 1) ?_ ?_ ?_ (f' := L')
        · intro y hy
          exact (hcont y (lt_of_lt_of_le hrs0 hy.1) hy.2).continuousWithinAt
        · intro y hy
          rw [interior_Ico] at hy
          exact (hder y (hrs0.trans hy.1) hy.2).hasDerivWithinAt
        · intro y hy
          rw [interior_Ico] at hy
          have hy0 : 0 < y := hrs0.trans hy.1
          rw [hL'form y hy0 hy.2]
          apply div_nonpos_of_nonpos_of_nonneg
          · have hsq : rs ^ 2 ≤ y ^ 2 := by nlinarith [hy.1, hy.2]
            have := mul_le_mul_of_nonneg_left hsq hb0
            nlinarith [hy.1, hy.2]
          · have : 0 < 1 - y := by linarith [hy.2]
            positivity
      exact hanti ⟨le_rfl, hrs1⟩ ⟨hle, hr1'⟩ hle
  have key := Real.exp_le_exp.2 hLle
  rw [hexp r hr0' hr1', hexp rs hrs0 hrs1] at key
  have hrsval : rs ^ b * (1 - rs) / (1 + rs) = criticalT (b + 1) := by
    rw [mul_div_assoc, hratio, hT]
    ring
  rw [hrsval, div_le_iff₀ (by linarith)] at key
  exact key
theorem TN_ratio_step (s t r R : ℝ) (ht : 0 ≤ t) (hts : t < s) (hs1 : s < 1) (hr0 : 0 ≤ r)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hphi : R * (1 - r) ≤ t * (1 + r)) :
    (R - s) / (R + s) ≤ r - (s - t) / 2 := by
  have hpos : 0 < R + s := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg (sub_nonneg.2 hts.le) hr0, mul_nonneg (sub_nonneg.2 hts.le) (sub_nonneg.2 hR1),
    mul_nonneg (sub_nonneg.2 hts.le) (sub_nonneg.2 hs1.le)]
theorem treePoly_neg' (b : ℕ) (hb : 1 ≤ b) (s : ℝ) (hs : criticalT (b + 1) < s) (hs1 : s < 1) :
    ∃ h : ℕ, treePoly b h s < 0 := by
  have ht0 : 0 ≤ criticalT (b + 1) := by
    have := TN_phi_le b hb 0 le_rfl zero_le_one
    simpa [zero_pow (show b ≠ 0 by omega)] using this
  have hs0 : 0 < s := by linarith
  by_contra hcon
  push Not at hcon
  let p : ℕ → ℝ := fun h => TN_P b h s false
  let n : ℕ → ℝ := fun h => TN_P b h s true
  have hp : ∀ h, 0 ≤ p h := fun h => by
    show 0 ≤ TN_P b h s false
    rw [← TN_treePoly_eq]
    exact hcon h
  have hrp : ∀ h, p (h + 1) = p h ^ b - s * n h ^ b := by
    intro h
    simp only [p, n, TN_P_succ]
    simp
    ring
  have hrn : ∀ h, n (h + 1) = p h ^ b + s * n h ^ b := by
    intro h
    simp only [p, n, TN_P_succ]
    simp
  have hn : ∀ h, 0 < n h ∧ p h ≤ n h := by
    intro h
    induction h with
    | zero =>
      simp only [p, n, TN_P_zero]
      simp
      constructor <;> linarith
    | succ h ih =>
      rw [hrp, hrn]
      have h1 : 0 < s * n h ^ b := mul_pos hs0 (pow_pos ih.1 b)
      have h2 : 0 ≤ p h ^ b := pow_nonneg (hp h) b
      constructor <;> linarith
  set δ := (s - criticalT (b + 1)) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hstep : ∀ h, p (h + 1) / n (h + 1) ≤ p h / n h - δ := by
    intro h
    obtain ⟨hn0, hpn⟩ := hn h
    set r := p h / n h with hr
    have hr0 : 0 ≤ r := div_nonneg (hp h) hn0.le
    have hr1 : r ≤ 1 := (div_le_one hn0).2 hpn
    have hph : p h = r * n h := by rw [hr]; field_simp
    have hnb : 0 < n h ^ b := pow_pos hn0 b
    have heq : p (h + 1) / n (h + 1) = (r ^ b - s) / (r ^ b + s) := by
      rw [hrp, hrn, hph, mul_pow]
      rw [show r ^ b * n h ^ b - s * n h ^ b = n h ^ b * (r ^ b - s) by ring,
        show r ^ b * n h ^ b + s * n h ^ b = n h ^ b * (r ^ b + s) by ring,
        mul_div_mul_left _ _ hnb.ne']
    rw [heq]
    exact TN_ratio_step s _ r (r ^ b) ht0 hs hs1 hr0 (pow_nonneg hr0 b) (pow_le_one₀ hr0 hr1)
      (TN_phi_le b hb r hr0 hr1)
  have hbound : ∀ h : ℕ, p h / n h ≤ 1 - h * δ := by
    intro h
    induction h with
    | zero =>
      have := hn 0
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact (div_le_one this.1).2 this.2
    | succ h ih =>
      have := hstep h
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have h1 := hbound N
  have h2 : 0 ≤ p N / n N := div_nonneg (hp N) (hn N).1.le
  have h3 : 1 < N * δ := by
    rw [div_lt_iff₀ hδpos] at hN
    linarith
  linarith
end SPE_TW

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SPE_TP42
open SharpPauliEntanglement.Exact SPE_TW
variable {V : Type}
def RelIn (G : SimpleGraph V) (C : Finset V) (a b : V) : Prop := a ∈ C ∧ b ∈ C ∧ G.Adj a b
theorem relIn_symm (G : SimpleGraph V) (C : Finset V) {a b : V} (h : RelIn G C a b) :
    RelIn G C b a := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem rtg_symm (G : SimpleGraph V) (C : Finset V) {a b : V}
    (h : Relation.ReflTransGen (RelIn G C) a b) : Relation.ReflTransGen (RelIn G C) b a :=
  by
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (relIn_symm G C hbc) ih
theorem rtg_mono (G : SimpleGraph V) {C D : Finset V} (hCD : C ⊆ D) {a b : V}
    (h : Relation.ReflTransGen (RelIn G C) a b) : Relation.ReflTransGen (RelIn G D) a b :=
  Relation.ReflTransGen.mono (fun _ _ h => ⟨hCD h.1, hCD h.2.1, h.2.2⟩) _ _ h
theorem preconnected_iff (G : SimpleGraph V) (C : Finset V) :
    (G.induce (C : Set V)).Preconnected ↔
      ∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w := by
  constructor
  · intro h v hv w hw
    have hr := h ⟨v, hv⟩ ⟨w, hw⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have := Relation.ReflTransGen.lift (fun x : (C : Set V) => (x : V))
      (p := RelIn G C) (fun a b hab => ⟨a.2, b.2, by simpa using hab⟩) _ _ hr
    simpa using this
  · intro h x y
    have hr := h x.1 x.2 y.1 y.2
    have key : ∀ w, Relation.ReflTransGen (RelIn G C) x.1 w → ∀ hw : w ∈ C,
        (G.induce (C : Set V)).Reachable x ⟨w, hw⟩ := by
      intro w hxw
      induction hxw with
      | refl => intro hw; exact SimpleGraph.Reachable.refl _
      | tail _ hbc ih =>
        intro hw
        refine (ih hbc.1).trans ?_
        exact SimpleGraph.Adj.reachable (by simpa using hbc.2.2)
    exact key y.1 hr y.2
theorem mem_components_iff (G : SimpleGraph V) [DecidableEq V] (U C : Finset V) :
    C ∈ components G U ↔ C ⊆ U ∧ C.Nonempty ∧
      (∀ v ∈ C, ∀ w ∈ C, Relation.ReflTransGen (RelIn G C) v w) ∧
      (∀ i ∈ C, ∀ j ∈ U, G.Adj i j → j ∈ C) := by
  unfold components ConnectedSet
  simp only [Finset.mem_filter, Finset.mem_powerset, preconnected_iff]
  tauto
def compOf (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) : Finset V :=
  U.filter (fun w => Relation.ReflTransGen (RelIn G U) v w)
theorem rtg_in_comp (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) (w : V)
    (h : Relation.ReflTransGen (RelIn G U) v w) (hv : v ∈ U) :
    Relation.ReflTransGen (RelIn G (compOf G U v)) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hvb hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨?_, ?_, hbc.2.2⟩
    · exact Finset.mem_filter.2 ⟨hbc.1, hvb⟩
    · exact Finset.mem_filter.2 ⟨hbc.2.1, hvb.tail hbc⟩
theorem compOf_mem (G : SimpleGraph V) [DecidableEq V] (U : Finset V) (v : V) (hv : v ∈ U) :
    compOf G U v ∈ components G U := by
  rw [mem_components_iff]
  refine ⟨Finset.filter_subset _ _, ⟨v, Finset.mem_filter.2 ⟨hv, .refl⟩⟩, ?_, ?_⟩
  · intro a ha b hb
    have ha' := rtg_in_comp G U v a (Finset.mem_filter.1 ha).2 hv
    have hb' := rtg_in_comp G U v b (Finset.mem_filter.1 hb).2 hv
    exact (rtg_symm G _ ha').trans hb'
  · intro i hi j hj hij
    have hi' := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hj, hi'.2.tail ⟨hi'.1, hj, hij⟩⟩
theorem eq_compOf (G : SimpleGraph V) [DecidableEq V] (U C : Finset V) (hC : C ∈ components G U)
    (v : V) (hv : v ∈ C) : C = compOf G U v := by
  rw [mem_components_iff] at hC
  obtain ⟨hCU, -, hconn, hclosed⟩ := hC
  ext w
  constructor
  · intro hw
    exact Finset.mem_filter.2 ⟨hCU hw, rtg_mono G hCU (hconn v hv w hw)⟩
  · intro hw
    have key : ∀ x, Relation.ReflTransGen (RelIn G U) v x → x ∈ C := by
      intro x hx
      induction hx with
      | refl => exact hv
      | tail _ hbc ih => exact hclosed _ ih _ hbc.2.1 hbc.2.2
    exact key w (Finset.mem_filter.1 hw).2
theorem comp_eq_of_mem_OLD (G : SimpleGraph V) [DecidableEq V] (U C D : Finset V)
    (hC : C ∈ components G U) (hD : D ∈ components G U) (v : V) (hvC : v ∈ C) (hvD : v ∈ D) :
    C = D := by
  rw [eq_compOf G U C hC v hvC, eq_compOf G U D hD v hvD]
theorem comp_subset (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C ⊆ U := ((mem_components_iff G U C).1 hC).1
theorem comp_nonempty (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C.Nonempty := ((mem_components_iff G U C).1 hC).2.1
theorem comp_eq_of_mem (G : SimpleGraph V) [DecidableEq V] (U C D : Finset V)
    (hC : C ∈ components G U) (hD : D ∈ components G U) (v : V) (hvC : v ∈ C) (hvD : v ∈ D) :
    C = D := by
  rw [eq_compOf G U C hC v hvC, eq_compOf G U D hD v hvD]
theorem comp_nonempty_h (G : SimpleGraph V) [DecidableEq V] {U C : Finset V}
    (hC : C ∈ components G U) : C.Nonempty := ((mem_components_iff G U C).1 hC).2.1
def rho {b : ℕ} (U : Finset (List (Fin b))) (p : List (Fin b)) : List (Fin b) :=
  if p ≠ [] ∧ p.dropLast ∈ U then rho U p.dropLast else p
termination_by p.length
decreasing_by
  rw [List.length_dropLast]
  have : p.length ≠ 0 := by simpa using (show p ≠ [] from by tauto)
  omega
theorem rho_of_parent {b : ℕ} (U : Finset (List (Fin b))) (p : List (Fin b))
    (hp : p ≠ []) (hpar : p.dropLast ∈ U) : rho U p = rho U p.dropLast := by
  rw [rho]; rw [if_pos ⟨hp, hpar⟩]
theorem rho_of_root {b : ℕ} (U : Finset (List (Fin b))) (p : List (Fin b))
    (h : ¬ (p ≠ [] ∧ p.dropLast ∈ U)) : rho U p = p := by
  rw [rho]; rw [if_neg h]
theorem rho_reach {b : ℕ} (G : SimpleGraph (List (Fin b))) (hG : ∀ p : List (Fin b), p ≠ [] →
      G.Adj p.dropLast p)
    (U : Finset (List (Fin b))) : ∀ n, ∀ p : List (Fin b), p.length = n → p ∈ U →
      Relation.ReflTransGen (RelIn G U) p (rho U p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hp
    by_cases h : p ≠ [] ∧ p.dropLast ∈ U
    · rw [rho_of_parent U p h.1 h.2]
      have hlen : p.dropLast.length < n := by
        rw [List.length_dropLast, ← hn]
        have : p.length ≠ 0 := by simpa using h.1
        omega
      exact Relation.ReflTransGen.head ⟨hp, h.2, (hG p h.1).symm⟩
        (ih _ hlen p.dropLast rfl h.2)
    · rw [rho_of_root U p h]
theorem tree_adj_cases {b : ℕ} (p q : List (Fin b)) (h : (completeTreeGraph b).Adj p q) :
    (q ≠ [] ∧ q.dropLast = p) ∨ (p ≠ [] ∧ p.dropLast = q) := by
  rcases h.2 with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · left; exact ⟨by simp, by simp⟩
  · right; exact ⟨by simp, by simp⟩
theorem rho_adj {b : ℕ} (U : Finset (List (Fin b))) (p q : List (Fin b)) (hp : p ∈ U)
    (hq : q ∈ U) (h : (completeTreeGraph b).Adj p q) : rho U p = rho U q := by
  rcases tree_adj_cases p q h with ⟨hne, hd⟩ | ⟨hne, hd⟩
  · rw [rho_of_parent U q hne (hd ▸ hp), hd]
  · rw [rho_of_parent U p hne (hd ▸ hq), hd]
theorem completeTree_parent_adj (b : ℕ) (p : List (Fin b)) (hp : p ≠ []) :
    (completeTreeGraph b).Adj p.dropLast p := by
  refine ⟨?_, Or.inl ⟨p.getLast hp, (List.dropLast_append_getLast hp).symm⟩⟩
  intro h
  have := congrArg List.length h
  rw [List.length_dropLast] at this
  have : p.length ≠ 0 := by simpa using hp
  omega
def IsRoot {b : ℕ} (U : Finset (List (Fin b))) (p : List (Fin b)) : Prop :=
  ¬ (p ≠ [] ∧ p.dropLast ∈ U)
theorem rho_isRoot {b : ℕ} (U : Finset (List (Fin b))) : ∀ n, ∀ p : List (Fin b), p.length = n →
    IsRoot U (rho U p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn
    by_cases h : p ≠ [] ∧ p.dropLast ∈ U
    · rw [rho_of_parent U p h.1 h.2]
      have hlen : p.dropLast.length < n := by
        rw [List.length_dropLast, ← hn]
        have : p.length ≠ 0 := by simpa using h.1
        omega
      exact ih _ hlen _ rfl
    · rw [rho_of_root U p h]; exact h
theorem card_components_tree {b : ℕ} (U : Finset (List (Fin b))) :
    (components (completeTreeGraph b) U).card = (U.filter (fun p => IsRoot U p)).card := by
  set G := completeTreeGraph b
  have hreach : ∀ p ∈ U, Relation.ReflTransGen (RelIn G U) p (rho U p) :=
    fun p hp => rho_reach G (completeTree_parent_adj b) U _ p rfl hp
  have hconst : ∀ C ∈ components G U, ∀ x ∈ C, ∀ y ∈ C, rho U x = rho U y := by
    intro C hC x hx y hy
    have hc := (mem_components_iff G U C).1 hC
    have key : ∀ z, Relation.ReflTransGen (RelIn G C) x z → rho U x = rho U z := by
      intro z hz
      induction hz with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (rho_adj U _ _ (hc.1 hbc.1) (hc.1 hbc.2.1) hbc.2.2)
    exact key y (hc.2.2.1 x hx y hy)
  have hrhoC : ∀ C ∈ components G U, ∀ x ∈ C, rho U x ∈ C := by
    intro C hC x hx
    rw [eq_compOf G U C hC x hx]
    have hxU := (mem_components_iff G U C).1 hC |>.1 hx
    have hmem : rho U x ∈ U := by
      rcases Relation.ReflTransGen.cases_tail (hreach x hxU) with h | ⟨c, -, hc⟩
      · rw [h]; exact hxU
      · exact hc.2.1
    exact Finset.mem_filter.2 ⟨hmem, hreach x hxU⟩
  refine Finset.card_bij (fun C hC => rho U (comp_nonempty_h G hC).choose) ?_ ?_ ?_
  · intro C hC
    have hx := (comp_nonempty_h G hC).choose_spec
    have hxU := ((mem_components_iff G U C).1 hC).1 hx
    exact Finset.mem_filter.2 ⟨((mem_components_iff G U C).1 hC).1 (hrhoC C hC _ hx),
      rho_isRoot U _ _ rfl⟩
  · intro C hC D hD heq
    have hx := (comp_nonempty_h G hC).choose_spec
    have hy := (comp_nonempty_h G hD).choose_spec
    exact comp_eq_of_mem G U C D hC hD _ (hrhoC C hC _ hx) (heq ▸ hrhoC D hD _ hy)
  · intro r hr
    obtain ⟨hrU, hroot⟩ := Finset.mem_filter.1 hr
    refine ⟨compOf G U r, compOf_mem G U r hrU, ?_⟩
    have hx := (comp_nonempty_h G (compOf_mem G U r hrU)).choose_spec
    rw [hconst _ (compOf_mem G U r hrU) _ hx r (Finset.mem_filter.2 ⟨hrU, .refl⟩),
      rho_of_root U r hroot]
theorem sign_eq {b : ℕ} (U : Finset (List (Fin b))) :
    (-1 : ℝ) ^ (components (completeTreeGraph b) U).card = (-1 : ℝ) ^ (U.card + edgeCount U) := by
  rw [card_components_tree]
  have hsum : (U.filter (fun p => IsRoot U p)).card + edgeCount U = U.card := by
    unfold edgeCount IsRoot
    rw [add_comm]
    convert Finset.card_filter_add_card_filter_not (s := U)
      (fun p => p ≠ [] ∧ p.dropLast ∈ U) using 3
    ext a; simp only [Finset.mem_filter]
  rw [← hsum, show (U.filter (fun p => IsRoot U p)).card + edgeCount U + edgeCount U =
      (U.filter (fun p => IsRoot U p)).card + 2 * edgeCount U by ring, pow_add, pow_mul]
  simp
theorem componentPolynomial_eq (b h : ℕ) (s : ℝ) :
    componentPolynomial (completeTreeGraph b) (completeTreeVertices b h) s = treePoly b h s := by
  unfold componentPolynomial treePoly
  refine Finset.sum_congr rfl (fun U _ => ?_)
  rw [sign_eq]
end SPE_TP42
open SharpPauliEntanglement.Exact SPE_TP42
theorem solution (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (s : ℝ) (hs : criticalT Δ < s) (hs1 : s < 1) :
    ∃ h : ℕ, componentPolynomial (completeTreeGraph (Δ - 1))
      (completeTreeVertices (Δ - 1) h) s < 0 := by
  have hΔ' : Δ - 1 + 1 = Δ := by omega
  obtain ⟨h, hh⟩ := SPE_TW.treePoly_neg' (Δ - 1) (by omega) s (by rw [hΔ']; exact hs) hs1
  exact ⟨h, by rw [@componentPolynomial_eq (Δ - 1) h s]; exact hh⟩
