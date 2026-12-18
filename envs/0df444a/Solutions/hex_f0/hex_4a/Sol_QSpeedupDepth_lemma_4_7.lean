-- Prove2me | solution 1 for QSpeedupDepth.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:36:59.173251+00:00
-- url     : https://prove2.me/submissions/b0de1fb6-ec84-47b6-a96c-e63bf1595331

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_4c.hex_f3.Def_QSpeedupDepth_Restrictions
import Theorems.hex_6a.hex_1a.Thm_QSpeedupDepth_proposition_9_1

set_option autoImplicit false

open QSpeedupDepth

namespace L47

open ParallelQueryAlg

/-! ## Part 1: total query weight of a 1-parallel algorithm is at most `t` -/

lemma norm_oracle {N t anc : ℕ} (x : Cube N) (v : QState N t anc) :
    ‖oracle x v‖ = ‖v‖ := by
  have hph : ∀ b : QBasis N t anc, ‖phase x b‖ = 1 := by
    intro b
    unfold phase
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs <;> simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [oracle, PiLp.toLp_apply, norm_mul, hph, one_mul]

lemma norm_preAux {N t d : ℕ} (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (k : ℕ) (h : k < d), ‖A.preAux x k h‖ = 1
  | 0, h => by
      simp only [preAux, LinearIsometryEquiv.norm_map]
      exact A.init_norm
  | k + 1, h => by
      simp only [preAux, LinearIsometryEquiv.norm_map, norm_oracle]
      exact norm_preAux A x k (Nat.lt_of_succ_lt h)

lemma norm_psi_le {N t d : ℕ} (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) :
    ‖A.psi r x‖ ≤ 1 := by
  unfold psi
  split_ifs with h
  · exact (norm_preAux A x _ _).le
  · simp

lemma sum_sq_le {N t anc : ℕ} (v : QState N t anc) (hv : ‖v‖ ≤ 1) :
    ∑ b, ‖v b‖ ^ 2 ≤ 1 := by
  have h := EuclideanSpace.norm_eq v
  have h2 : ‖v‖ ^ 2 = ∑ b, ‖v b‖ ^ 2 := by
    rw [h, Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)]
  rw [← h2]
  have h0 := norm_nonneg v
  nlinarith

lemma qset_one {N anc : ℕ} (b : QBasis N 1 anc) : qset b = {(b.1 0).1} := by
  unfold qset
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    rw [Fin.fin_one_eq_zero j]
  · intro h
    exact ⟨0, h.symm⟩

lemma sum_w_le {N t : ℕ} (A : ParallelQueryAlg N 1 t) (r : ℕ) (x : Cube N) :
    ∑ i, A.w i r x ≤ 1 := by
  unfold w
  have h : ∀ i : Fin N, ∑ b ∈ Finset.univ.filter (fun b : QBasis N 1 A.anc => i ∈ qset b),
      ‖(A.psi r x) b‖ ^ 2 =
      ∑ b : QBasis N 1 A.anc, if (b.1 0).1 = i then ‖(A.psi r x) b‖ ^ 2 else 0 := by
    intro i
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [qset_one, Finset.mem_singleton]
    by_cases hb : (b.1 0).1 = i
    · simp [hb]
    · simp [hb, Ne.symm hb]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact sum_sq_le _ (norm_psi_le A r x)

lemma w_nonneg {N t d : ℕ} (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x : Cube N) :
    0 ≤ A.w i r x :=
  Finset.sum_nonneg fun b _ => sq_nonneg _

lemma W_nonneg {N t d : ℕ} (A : ParallelQueryAlg N t d) (i : Fin N) (x : Cube N) :
    0 ≤ A.W i x :=
  Finset.sum_nonneg fun r _ => w_nonneg A i r x

lemma sum_W_le {N t : ℕ} (A : ParallelQueryAlg N 1 t) (x : Cube N) :
    ∑ i, A.W i x ≤ t := by
  unfold W
  rw [Finset.sum_comm]
  calc ∑ r ∈ Finset.Icc 1 t, ∑ i, A.w i r x ≤ ∑ r ∈ Finset.Icc 1 t, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ => sum_w_le A r x
    _ = t := by simp

/-! ## Part 2: restricted weights -/

open Classical in
lemma consistent_nonempty {N : ℕ} (π : Restr N) :
    (Finset.univ.filter (fun x : Cube N => π.Consistent x)).Nonempty := by
  refine ⟨π.apply (fun _ => false), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Restr.Consistent Restr.apply
  funext i
  cases π i <;> rfl

lemma Wpi_nonneg {N t d : ℕ} (A : ParallelQueryAlg N t d) (π : Restr N) (i : Fin N) :
    0 ≤ A.Wpi π i := by
  unfold Wpi
  split_ifs
  · exact le_refl 0
  · exact div_nonneg (Finset.sum_nonneg fun x _ => W_nonneg A i x) (Nat.cast_nonneg _)

open Classical in
lemma Wpi_le {N t d : ℕ} (A : ParallelQueryAlg N t d) (π : Restr N) (i : Fin N) :
    A.Wpi π i ≤ (∑ x ∈ Finset.univ.filter (fun x : Cube N => π.Consistent x), A.W i x) /
      ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) := by
  unfold Wpi
  split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun x _ => W_nonneg A i x) (Nat.cast_nonneg _)
  · exact le_refl _

lemma Wpi_fixed {N t d : ℕ} (A : ParallelQueryAlg N t d) (π : Restr N) (i : Fin N)
    (h : (π i).isSome) : A.Wpi π i = 0 := by
  unfold Wpi
  rw [if_pos h]

lemma Ppi_nonneg {N t d : ℕ} (A : ParallelQueryAlg N t d) (π : Restr N) : 0 ≤ A.Ppi π :=
  Finset.sum_nonneg fun i _ => Wpi_nonneg A π i

open Classical in
lemma Ppi_le {N t : ℕ} (A : ParallelQueryAlg N 1 t) (π : Restr N) : A.Ppi π ≤ t := by
  unfold Ppi
  have hS : (0 : ℝ) < ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) := by
    exact_mod_cast (consistent_nonempty π).card_pos
  calc ∑ i, A.Wpi π i
      ≤ ∑ i, (∑ x ∈ Finset.univ.filter (fun x : Cube N => π.Consistent x), A.W i x) /
          ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) :=
        Finset.sum_le_sum fun i _ => Wpi_le A π i
    _ = (∑ x ∈ Finset.univ.filter (fun x : Cube N => π.Consistent x), ∑ i, A.W i x) /
          ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ x ∈ Finset.univ.filter (fun x : Cube N => π.Consistent x), (t : ℝ)) /
          ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) := by
        gcongr with x hx
        exact sum_W_le A x
    _ = t := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp

/-! ## Part 3: the greedy tree -/

open Classical in
/-- The greedy tree of `Simulate`: query a coordinate of restricted weight `> η`, if any. -/
noncomputable def g {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) :
    Restr N → ℕ → QMAvsQCMAH.DTree (Fin N) Unit
  | _, 0 => QMAvsQCMAH.DTree.leaf ()
  | π, n + 1 => if h : ∃ i, η < A.Wpi π i then
      QMAvsQCMAH.DTree.node (Classical.choose h) (fun b => g A η (π.extend (Classical.choose h) b) n)
    else QMAvsQCMAH.DTree.leaf ()

open Classical in
/-- The restriction reached by input `x` at the end of the greedy procedure. -/
noncomputable def Lr {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) :
    Restr N → ℕ → Cube N → Restr N
  | π, 0, _ => π
  | π, n + 1, x => if h : ∃ i, η < A.Wpi π i then
      Lr A η (π.extend (Classical.choose h) (x (Classical.choose h))) n x
    else π

lemma g_depth {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) :
    ∀ (n : ℕ) (π : Restr N), (g A η π n).depth ≤ n
  | 0, π => by simp [g, QMAvsQCMAH.DTree.depth]
  | n + 1, π => by
    simp only [g]
    split_ifs with h
    · simp only [QMAvsQCMAH.DTree.depth]
      have h0 := g_depth A η n (π.extend (Classical.choose h) false)
      have h1 := g_depth A η n (π.extend (Classical.choose h) true)
      omega
    · simp [QMAvsQCMAH.DTree.depth]

lemma treePath_val {N : ℕ} {α : Type} (T : QMAvsQCMAH.DTree (Fin N) α) (x : Cube N) (j : Fin N) :
    treePath T x j = none ∨ treePath T x j = some (x j) := by
  induction T with
  | leaf o => left; rfl
  | node i k ih =>
    simp only [treePath, Restr.extend]
    by_cases hj : j = i
    · rw [hj, Function.update_self]; right; rfl
    · rw [Function.update_of_ne hj]; exact ih (x i)

lemma merge_g {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) :
    ∀ (n : ℕ) (π : Restr N) (x : Cube N),
      (fun j => (treePath (g A η π n) x j).or (π j)) = Lr A η π n x
  | 0, π, x => by funext j; simp [g, Lr, treePath, Restr.empty]
  | n + 1, π, x => by
    simp only [g, Lr]
    split_ifs with h
    · rw [← merge_g A η n (π.extend (Classical.choose h) (x (Classical.choose h))) x]
      funext j
      simp only [treePath, Restr.extend]
      by_cases hj : j = Classical.choose h
      · rw [hj, Function.update_self, Function.update_self]
        rcases treePath_val (g A η (Function.update π (Classical.choose h)
          (some (x (Classical.choose h)))) n) x (Classical.choose h) with h' | h'
        · rw [h']; rfl
        · rw [h']; rfl
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · funext j; simp [treePath, Restr.empty]

/-! ## Part 4: splitting on the queried coordinate -/

lemma consistent_iff {N : ℕ} (π : Restr N) (x : Cube N) :
    π.Consistent x ↔ ∀ j, (π j).getD (x j) = x j := by
  unfold Restr.Consistent Restr.apply
  exact funext_iff

lemma consistent_extend {N : ℕ} (π : Restr N) (i : Fin N) (hi : π i = none) (b : Bool)
    (x : Cube N) : (π.extend i b).Consistent x ↔ π.Consistent x ∧ x i = b := by
  rw [consistent_iff, consistent_iff]
  unfold Restr.extend
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · rw [hj, hi]; rfl
      · have := h j
        rwa [Function.update_of_ne hj] at this
    · have := h i
      rw [Function.update_self] at this
      exact this.symm
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · rw [hj, Function.update_self, h2]; rfl
    · rw [Function.update_of_ne hj]; exact h1 j

lemma consistent_update {N : ℕ} (π : Restr N) (i : Fin N) (hi : π i = none) (b : Bool)
    (x : Cube N) : π.Consistent (Function.update x i b) ↔ π.Consistent x := by
  rw [consistent_iff, consistent_iff]
  constructor
  · intro h j
    by_cases hj : j = i
    · rw [hj, hi]; rfl
    · have := h j
      rwa [Function.update_of_ne hj] at this
  · intro h j
    by_cases hj : j = i
    · rw [hj, hi]; rfl
    · rw [Function.update_of_ne hj]; exact h j

open Classical in
lemma card_split {N : ℕ} (π : Restr N) (i : Fin N) (hi : π i = none) (Q : Cube N → Prop)
    [DecidablePred Q] :
    ((Finset.univ.filter (fun x : Cube N => π.Consistent x ∧ Q x)).card : ℝ) =
      ((Finset.univ.filter (fun x : Cube N => (π.extend i false).Consistent x ∧ Q x)).card : ℝ) +
      ((Finset.univ.filter (fun x : Cube N => (π.extend i true).Consistent x ∧ Q x)).card : ℝ) := by
  simp only [Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [consistent_extend π i hi, consistent_extend π i hi]
  cases hx : x i <;> by_cases hc : π.Consistent x <;> by_cases hq : Q x <;> simp [hc, hq]

open Classical in
lemma card_half {N : ℕ} (π : Restr N) (i : Fin N) (hi : π i = none) :
    (Finset.univ.filter (fun x : Cube N => (π.extend i false).Consistent x)).card =
      (Finset.univ.filter (fun x : Cube N => (π.extend i true).Consistent x)).card := by
  refine Finset.card_bij' (fun x _ => Function.update x i true)
    (fun x _ => Function.update x i false) ?_ ?_ ?_ ?_
  all_goals intro x hx
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and, consistent_extend π i hi,
    consistent_update π i hi, Function.update_self, Function.update_idem, and_true] at hx ⊢
  all_goals first
    | exact hx.1
    | (rw [← hx.2]; exact Function.update_eq_self i x)

/-! ## Part 5: the exponential bound on the failure fraction -/

open Classical in
/-- Fraction of inputs consistent with `π` whose greedy leaf (within `n` steps) is not regular. -/
noncomputable def B {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) (π : Restr N) (n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun x : Cube N => π.Consistent x ∧ ¬ A.IsRegularAt (Lr A η π n x) η)).card : ℝ) /
    ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ)

open Classical in
lemma B_le_one {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) (π : Restr N) (n : ℕ) :
    B A η π n ≤ 1 := by
  unfold B
  have hS : (0 : ℝ) < ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ) := by
    exact_mod_cast (consistent_nonempty π).card_pos
  rw [div_le_one hS]
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1)

open Classical in
lemma B_stop {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) (π : Restr N) (n : ℕ)
    (h : ¬ ∃ i, η < A.Wpi π i) : B A η π (n + 1) = 0 := by
  unfold B
  have hreg : A.IsRegularAt π η := by
    intro i
    by_contra hc
    exact h ⟨i, lt_of_not_ge hc⟩
  have hL : ∀ x, Lr A η π (n + 1) x = π := by
    intro x
    simp only [Lr, dif_neg h]
  have : Finset.univ.filter (fun x : Cube N => π.Consistent x ∧
      ¬ A.IsRegularAt (Lr A η π (n + 1) x) η) = ∅ := by
    ext x
    simp [hL, hreg]
  rw [this, Finset.card_empty, Nat.cast_zero, zero_div]

open Classical in
lemma B_go {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) (hη : 0 < η) (π : Restr N) (n : ℕ)
    (h : ∃ i, η < A.Wpi π i) :
    π (Classical.choose h) = none ∧
    B A η π (n + 1) = (B A η (π.extend (Classical.choose h) false) n +
      B A η (π.extend (Classical.choose h) true) n) / 2 := by
  set i := Classical.choose h with hi_def
  have hspec : η < A.Wpi π i := Classical.choose_spec h
  have hfree : π i = none := by
    by_contra hc
    have : A.Wpi π i = 0 := Wpi_fixed A π i (Option.ne_none_iff_isSome.mp hc)
    linarith
  refine ⟨hfree, ?_⟩
  have hL : ∀ x, Lr A η π (n + 1) x = Lr A η (π.extend i (x i)) n x := by
    intro x
    simp only [Lr, dif_pos h]
    rfl
  unfold B
  have hnum := card_split π i hfree (fun x => ¬ A.IsRegularAt (Lr A η π (n + 1) x) η)
  have hden := card_split π i hfree (fun _ => True)
  simp only [and_true] at hden
  have hb : ∀ b : Bool, (Finset.univ.filter (fun x : Cube N => (π.extend i b).Consistent x ∧
      ¬ A.IsRegularAt (Lr A η π (n + 1) x) η)) =
      Finset.univ.filter (fun x : Cube N => (π.extend i b).Consistent x ∧
        ¬ A.IsRegularAt (Lr A η (π.extend i b) n x) η) := by
    intro b
    refine Finset.filter_congr fun x _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      have hxi : x i = b := ((consistent_extend π i hfree b x).mp h1).2
      refine ⟨h1, ?_⟩
      rw [hL, hxi] at h2
      exact h2
    · rintro ⟨h1, h2⟩
      have hxi : x i = b := ((consistent_extend π i hfree b x).mp h1).2
      refine ⟨h1, ?_⟩
      rw [hL, hxi]
      exact h2
  rw [hnum, hden, hb false, hb true]
  have hhalf := card_half π i hfree
  have hpos : (0 : ℝ) < ((Finset.univ.filter
      (fun x : Cube N => (π.extend i false).Consistent x)).card : ℝ) := by
    exact_mod_cast (consistent_nonempty (π.extend i false)).card_pos
  rw [← hhalf]
  field_simp
  ring

lemma exp_avg_le (a b : ℝ) :
    (Real.exp a + Real.exp b) / 2 ≤ Real.exp ((a + b) / 2 + (a - b) ^ 2 / 8) := by
  have h1 : Real.exp a + Real.exp b = 2 * Real.exp ((a + b) / 2) * Real.cosh ((a - b) / 2) := by
    rw [Real.cosh_eq]
    have e1 : Real.exp a = Real.exp ((a + b) / 2) * Real.exp ((a - b) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp b = Real.exp ((a + b) / 2) * Real.exp (-((a - b) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2]
    ring
  rw [h1, Real.exp_add]
  have h2 := Real.cosh_le_exp_half_sq ((a - b) / 2)
  have h3 : ((a - b) / 2) ^ 2 / 2 = (a - b) ^ 2 / 8 := by ring
  rw [h3] at h2
  have h4 := Real.exp_pos ((a + b) / 2)
  nlinarith

lemma B_bound {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) (hη : 0 < η) (T : ℝ) (hT : 0 < T)
    (hPT : ∀ π, A.Ppi π ≤ T) :
    ∀ (n : ℕ) (π : Restr N), B A η π n ≤ Real.exp ((4 * η / T ^ 2) * (A.Ppi π - n * (η / 2)))
  | 0, π => by
      have hl : 0 ≤ (4 * η / T ^ 2) * (A.Ppi π - (0 : ℕ) * (η / 2)) := by
        have := Ppi_nonneg A π
        have : 0 < 4 * η / T ^ 2 := by positivity
        push_cast
        nlinarith
      exact (B_le_one A η π 0).trans (Real.one_le_exp hl)
  | n + 1, π => by
      by_cases h : ∃ i, η < A.Wpi π i
      · obtain ⟨hfree, hrec⟩ := B_go A η hη π n h
        rw [hrec]
        set i := Classical.choose h
        have hspec : η < A.Wpi π i := Classical.choose_spec h
        have h0 := B_bound A η hη T hT hPT n (π.extend i false)
        have h1 := B_bound A η hη T hT hPT n (π.extend i true)
        have hprop := proposition_9_1 N t A π i hfree
        set lam := 4 * η / T ^ 2 with hlam
        set P0 := A.Ppi (π.extend i false)
        set P1 := A.Ppi (π.extend i true)
        have hP0 := Ppi_nonneg A (π.extend i false)
        have hP1 := Ppi_nonneg A (π.extend i true)
        have hP0T := hPT (π.extend i false)
        have hP1T := hPT (π.extend i true)
        have hlam0 : 0 < lam := by positivity
        have hlamT : lam * T ^ 2 = 4 * η := by rw [hlam]; field_simp
        have havg := exp_avg_le (lam * (P0 - n * (η / 2))) (lam * (P1 - n * (η / 2)))
        have hsq : (P0 - P1) ^ 2 ≤ T ^ 2 := by nlinarith
        calc (B A η (π.extend i false) n + B A η (π.extend i true) n) / 2
            ≤ (Real.exp (lam * (P0 - n * (η / 2))) + Real.exp (lam * (P1 - n * (η / 2)))) / 2 := by
              linarith
          _ ≤ Real.exp ((lam * (P0 - n * (η / 2)) + lam * (P1 - n * (η / 2))) / 2 +
                (lam * (P0 - n * (η / 2)) - lam * (P1 - n * (η / 2))) ^ 2 / 8) := havg
          _ ≤ Real.exp (lam * (A.Ppi π - ((n + 1 : ℕ) : ℝ) * (η / 2))) := by
              apply Real.exp_le_exp.mpr
              have e1 : (lam * (P0 - n * (η / 2)) + lam * (P1 - n * (η / 2))) / 2 =
                  lam * ((P0 + P1) / 2 - n * (η / 2)) := by ring
              have e2 : (lam * (P0 - n * (η / 2)) - lam * (P1 - n * (η / 2))) ^ 2 / 8 =
                  lam * (lam * (P0 - P1) ^ 2) / 8 := by ring
              rw [e1, e2, hprop]
              have e3 : lam * (P0 - P1) ^ 2 ≤ 4 * η := by
                rw [← hlamT]; exact mul_le_mul_of_nonneg_left hsq hlam0.le
              push_cast
              nlinarith
      · rw [B_stop A η π n h]
        exact (Real.exp_pos _).le

/-! ## Part 6: from the greedy leaf to the tree path -/

open Classical in
lemma prX_eq {N t : ℕ} (A : ParallelQueryAlg N 1 t) (η : ℝ) (n : ℕ) :
    prX (fun x => A.IsRegularAt (treePath (g A η (Restr.empty N) n) x) η) =
      1 - B A η (Restr.empty N) n := by
  have htp : ∀ x, treePath (g A η (Restr.empty N) n) x = Lr A η (Restr.empty N) n x := by
    intro x
    rw [← merge_g A η n (Restr.empty N) x]
    funext j
    simp [Restr.empty]
  have hcons : ∀ x : Cube N, (Restr.empty N).Consistent x := by
    intro x
    rfl
  have hcard : ((Finset.univ : Finset (Cube N)).card : ℝ) = 2 ^ N := by
    simp [Finset.card_univ]
  unfold prX B
  simp only [htp, hcons, true_and, Finset.filter_true]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cube N)))
    (fun x => A.IsRegularAt (Lr A η (Restr.empty N) n x) η)
  have hc' : ((Finset.univ.filter (fun x : Cube N => A.IsRegularAt (Lr A η (Restr.empty N) n x) η)).card : ℝ) +
      ((Finset.univ.filter (fun x : Cube N => ¬ A.IsRegularAt (Lr A η (Restr.empty N) n x) η)).card : ℝ) =
      2 ^ N := by
    rw [← hcard]; exact_mod_cast hc
  rw [hcard]
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  field_simp
  linarith

end L47

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (N t : ℕ) (A : ParallelQueryAlg N 1 t) (η δ : ℝ),
    0 < η → 0 < δ → δ ≤ 1 →
      ∃ T : QMAvsQCMAH.DTree (Fin N) Unit, (T.depth : ℝ) ≤ C * (1 + t + 1 / η + Real.log (1 / δ)) ^ C ∧
        1 - δ ≤ prX (fun x => A.IsRegularAt (treePath T x) η) := by
  refine ⟨6, by norm_num, ?_⟩
  intro N t A η δ hη hδ hδ1
  set T : ℝ := max (t : ℝ) 1 with hTdef
  have hT1 : 1 ≤ T := le_max_right _ _
  have hT0 : 0 < T := by linarith
  set L := Real.log (1 / δ) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hδ |>.mpr hδ1)
  set x0 : ℝ := 2 * T / η + T ^ 2 * L / (2 * η ^ 2) with hx0
  have hx0nn : 0 ≤ x0 := by positivity
  set D : ℕ := ⌈x0⌉₊ with hD
  refine ⟨L47.g A η (Restr.empty N) D, ?_, ?_⟩
  · have hdep : ((L47.g A η (Restr.empty N) D).depth : ℝ) ≤ D := by
      exact_mod_cast L47.g_depth A η D _
    have hDle : (D : ℝ) ≤ x0 + 1 := (Nat.ceil_lt_add_one hx0nn).le
    have hη' : 0 ≤ 1 / η := by positivity
    set s : ℝ := 1 + (t : ℝ) + 1 / η + L with hs
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hs1 : 1 ≤ s := by linarith
    have hTs : T ≤ s := max_le (by linarith) (by linarith)
    have hηs : 1 / η ≤ s := by linarith
    have hLs : L ≤ s := by linarith
    have hrpow : s ^ (6 : ℝ) = s ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast s 6
    rw [hrpow]
    have hs0 : 0 ≤ s := by linarith
    have hs2 : s ^ 2 ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)
    have hs5 : s ^ 5 ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)
    have hs6 : 1 ≤ s ^ 6 := one_le_pow₀ hs1
    have h1 : 2 * T / η ≤ 2 * s ^ 2 := by
      have : 2 * T / η = 2 * (T * (1 / η)) := by ring
      rw [this]
      have : T * (1 / η) ≤ s * s := mul_le_mul hTs hηs hη' hs0
      nlinarith
    have h2 : T ^ 2 * L / (2 * η ^ 2) ≤ s ^ 5 / 2 := by
      have : T ^ 2 * L / (2 * η ^ 2) = (T ^ 2 * L * (1 / η) ^ 2) / 2 := by
        field_simp
      rw [this]
      have hT2 : T ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hT0.le hTs 2
      have hη2 : (1 / η) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hη' hηs 2
      have : T ^ 2 * L * (1 / η) ^ 2 ≤ s ^ 2 * s * s ^ 2 := by
        apply mul_le_mul (mul_le_mul hT2 hLs hL (by positivity)) hη2 (by positivity) (by positivity)
      have e : s ^ 2 * s * s ^ 2 = s ^ 5 := by ring
      linarith
    calc ((L47.g A η (Restr.empty N) D).depth : ℝ) ≤ D := hdep
      _ ≤ x0 + 1 := hDle
      _ ≤ 2 * s ^ 2 + s ^ 5 / 2 + 1 := by rw [hx0]; linarith
      _ ≤ 6 * s ^ 6 := by linarith
  · rw [L47.prX_eq]
    have hB := L47.B_bound A η hη T hT0
      (fun π => (L47.Ppi_le A π).trans (le_max_left _ _)) D (Restr.empty N)
    have hP : A.Ppi (Restr.empty N) ≤ T := (L47.Ppi_le A _).trans (le_max_left _ _)
    have hDx : x0 ≤ (D : ℝ) := Nat.le_ceil x0
    have hlam : 0 < 4 * η / T ^ 2 := by positivity
    have e : (4 * η / T ^ 2) * (T - x0 * (η / 2)) = -L := by
      rw [hx0]; field_simp; ring
    have hle : (4 * η / T ^ 2) * (A.Ppi (Restr.empty N) - D * (η / 2)) ≤ -L := by
      rw [← e]
      apply mul_le_mul_of_nonneg_left _ hlam.le
      nlinarith
    have hexp : Real.exp ((4 * η / T ^ 2) * (A.Ppi (Restr.empty N) - D * (η / 2))) ≤ δ := by
      calc Real.exp ((4 * η / T ^ 2) * (A.Ppi (Restr.empty N) - D * (η / 2)))
          ≤ Real.exp (-L) := Real.exp_le_exp.mpr hle
        _ = δ := by
          rw [hLdef, Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
    linarith
