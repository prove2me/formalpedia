-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.haar_mass_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:35.111117+00:00
-- url     : https://prove2.me/submissions/1d669e3e-5d45-415e-8e95-3fe16cc1d205

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Theorems.hex_b7.hex_55.Thm_BrickworkPorterThomas_Convergence_haar_column_tensor_moments
namespace BPT_F3C
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def S (j : ℕ) (w : Fin j → ι → ℝ) : ℝ :=
  ∑ x : Fin j → ι, ∑ π : Equiv.Perm (Fin j), if ∀ a, x a = x (π a) then ∏ a, w a (x a) else 0
lemma swap_inv {j : ℕ} (x : Fin (j + 1) → ι) (p : Fin (j + 1)) (h : x 0 = x p) (k : Fin (j + 1)) :
    x (Equiv.swap 0 p k) = x k := by
  rcases eq_or_ne k 0 with rfl | h0
  · simp [h]
  rcases eq_or_ne k p with rfl | hp
  · simp [h]
  · rw [Equiv.swap_apply_of_ne_of_ne h0 hp]
lemma cond_iff {j : ℕ} (x0 : ι) (x' : Fin j → ι) (p : Fin (j + 1)) (e : Equiv.Perm (Fin j)) :
    (∀ a, (Fin.cons x0 x' : Fin (j + 1) → ι) a =
        (Fin.cons x0 x' : Fin (j + 1) → ι) (Equiv.Perm.decomposeFin.symm (p, e) a)) ↔
      ((∀ i, x' i = x' (e i)) ∧ (Fin.cons x0 x' : Fin (j + 1) → ι) p = x0) := by
  set x : Fin (j + 1) → ι := Fin.cons x0 x' with hx
  constructor
  · intro h
    have h0 : x 0 = x p := by simpa [Equiv.Perm.decomposeFin_symm_apply_zero] using h 0
    refine ⟨fun i => ?_, by rw [← h0]; simp [x]⟩
    have := h i.succ
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, swap_inv x p h0] at this
    simpa [x] using this
  · rintro ⟨hi, hp⟩ a
    have h0 : x 0 = x p := by rw [hp]; simp [x]
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [Equiv.Perm.decomposeFin_symm_apply_zero]; exact h0
    · rw [Equiv.Perm.decomposeFin_symm_apply_succ, swap_inv x p h0]; simpa [x] using hi i
lemma S_succ (j : ℕ) (w : Fin (j + 1) → ι → ℝ) :
    S (j + 1) w = (∑ z, w 0 z) * S j (fun i => w i.succ) +
      ∑ q : Fin j, S j (Function.update (fun i => w i.succ) q (fun z => w q.succ z * w 0 z)) := by
  classical
  set w' : Fin j → ι → ℝ := fun i => w i.succ
  let T : (Fin j → ι) → Equiv.Perm (Fin j) → ℝ := fun x' e =>
    if ∀ i, x' i = x' (e i) then ∏ i, w' i (x' i) else 0
  have hL : S (j + 1) w = ∑ x0 : ι, ∑ x' : Fin j → ι, ∑ e : Equiv.Perm (Fin j),
      T x' e * (w 0 x0 * ∑ p : Fin (j + 1),
        if (Fin.cons x0 x' : Fin (j + 1) → ι) p = x0 then 1 else 0) := by
    unfold S
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [← (Equiv.Perm.decomposeFin).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc := cond_iff x0 x' p e
    rw [show (Fin.consEquiv fun _ => ι) (x0, x') = (Fin.cons x0 x' : Fin (j + 1) → ι) from rfl]
    by_cases hB : ∀ i, x' i = x' (e i) <;>
      by_cases hA : (Fin.cons x0 x' : Fin (j + 1) → ι) p = x0
    · rw [if_pos (hc.mpr ⟨hB, hA⟩), if_pos hA]
      simp only [T, if_pos hB, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, w']; ring
    · rw [if_neg (fun h => hA (hc.mp h).2), if_neg hA]; ring
    · rw [if_neg (fun h => hB (hc.mp h).1)]; simp [T, hB]
    · rw [if_neg (fun h => hB (hc.mp h).1)]; simp [T, hB]
  have hp : ∀ (x0 : ι) (x' : Fin j → ι), (∑ p : Fin (j + 1),
      if (Fin.cons x0 x' : Fin (j + 1) → ι) p = x0 then (1 : ℝ) else 0) =
      1 + ∑ q : Fin j, if x' q = x0 then 1 else 0 := by
    intro x0 x'; rw [Fin.sum_univ_succ]; simp
  have hupd : ∀ (q : Fin j) (x' : Fin j → ι),
      (∏ i, Function.update w' q (fun z => w q.succ z * w 0 z) i (x' i)) =
        (∏ i, w' i (x' i)) * w 0 (x' q) := by
    intro q x'
    have : ∀ i, Function.update w' q (fun z => w q.succ z * w 0 z) i (x' i) =
        w' i (x' i) * (if i = q then w 0 (x' q) else 1) := by
      intro i
      by_cases h : i = q
      · subst h; simp [w']
      · simp [h, Function.update_apply]
    simp_rw [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  rw [hL]
  simp_rw [hp, mul_add, mul_one, Finset.sum_add_distrib]
  congr 1
  · calc ∑ x0 : ι, ∑ x' : Fin j → ι, ∑ e : Equiv.Perm (Fin j), T x' e * w 0 x0
        = ∑ x0 : ι, w 0 x0 * ∑ x' : Fin j → ι, ∑ e : Equiv.Perm (Fin j), T x' e := by
          refine Finset.sum_congr rfl fun x0 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
      _ = _ := by rw [← Finset.sum_mul]; rfl
  · have hq : ∀ q : Fin j, S j (Function.update w' q (fun z => w q.succ z * w 0 z)) =
        ∑ x' : Fin j → ι, ∑ e : Equiv.Perm (Fin j), T x' e * w 0 (x' q) := by
      intro q
      unfold S
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun e _ => ?_
      simp only [T]
      split_ifs
      · exact hupd q x'
      · simp
    simp_rw [hq]
    calc ∑ x0 : ι, ∑ x' : Fin j → ι, ∑ e : Equiv.Perm (Fin j),
          T x' e * (w 0 x0 * ∑ q : Fin j, if x' q = x0 then (1 : ℝ) else 0)
        = ∑ x' : Fin j → ι, ∑ e : Equiv.Perm (Fin j), ∑ q : Fin j,
            ∑ x0 : ι, T x' e * (w 0 x0 * if x' q = x0 then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ x' : Fin j → ι, ∑ e : Equiv.Perm (Fin j), ∑ q : Fin j, T x' e * w 0 (x' q) := by
          refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun q _ => ?_
          simp [Finset.sum_ite_eq]
      _ = ∑ x' : Fin j → ι, ∑ q : Fin j, ∑ e : Equiv.Perm (Fin j), T x' e * w 0 (x' q) :=
          Finset.sum_congr rfl fun x' _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
lemma S_zero (w : Fin 0 → ι → ℝ) : S 0 w = 1 := by
  simp [S]
lemma S_ind (T : Finset ι) (j : ℕ) :
    S j (fun _ y => if y ∈ T then (1 : ℝ) else 0) = ∏ i ∈ Finset.range j, ((T.card : ℝ) + i) := by
  induction j with
  | zero => simp [S_zero]
  | succ j ih =>
    rw [S_succ]
    have hu : ∀ q : Fin j, Function.update (fun _ : Fin j => fun y : ι => if y ∈ T then (1 : ℝ) else 0) q
        (fun z => (if z ∈ T then (1 : ℝ) else 0) * (if z ∈ T then 1 else 0)) =
        (fun _ y => if y ∈ T then (1 : ℝ) else 0) := by
      intro q
      have : (fun z : ι => (if z ∈ T then (1 : ℝ) else 0) * (if z ∈ T then 1 else 0)) =
          (fun y => if y ∈ T then (1 : ℝ) else 0) := by
        funext z; split_ifs <;> simp
      rw [this]; exact Function.update_eq_self _ _
    simp only [hu, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.prod_range_succ, Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
end BPT_F3C
namespace BPT_F3I
open BrickworkPorterThomas.Convergence MeasureTheory
variable {κ : Type} [Fintype κ] [DecidableEq κ]
instance haarSU_prob : IsProbabilityMeasure (haarSU κ) := ⟨Measure.haarMeasure_self⟩
instance haarSU_haar : (haarSU κ).IsHaarMeasure := by unfold haarSU; infer_instance
end BPT_F3I
open BPT_F3C BrickworkPorterThomas.Convergence MeasureTheory in
theorem solution (N : ℕ) (u : Bits N → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1)
    (T : Finset (Bits N)) (j : ℕ) :
    ∫ V, (∑ y ∈ T, ‖(Matrix.mulVec V.val u) y‖ ^ 2) ^ j ∂haarSU (Bits N) =
      ∏ i ∈ Finset.range j, (((T.card : ℝ) + i) / ((2 : ℝ) ^ N + i)) := by
  classical
  set ψ : SU (Bits N) → Bits N → ℂ := fun V => Matrix.mulVec V.val u with hψ
  have hψc : Continuous ψ := Continuous.matrix_mulVec continuous_subtype_val continuous_const
  let ind : Bits N → ℝ := fun y => if y ∈ T then 1 else 0
  have hexp : ∀ V, (∑ y ∈ T, ‖ψ V y‖ ^ 2) ^ j =
      ∑ x : Fin j → Bits N, (∏ a, ind (x a)) * ∏ a, ‖ψ V (x a)‖ ^ 2 := by
    intro V
    rw [← Finset.univ_inter T, ← Finset.sum_ite_mem, ← Fin.prod_const, Finset.prod_univ_sum,
      Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [ind]; split_ifs <;> simp
  have hP : ∀ x : Fin j → Bits N, ∫ V, ∏ a, ‖ψ V (x a)‖ ^ 2 ∂haarSU (Bits N) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin j) => ∀ a, x a = x (π a)).card : ℝ) /
        ∏ i : Fin j, ((2 : ℝ) ^ N + (i : ℕ)) := by
    intro x
    have h := haar_column_tensor_moments N u hu j x x
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  have hint : ∀ x : Fin j → Bits N,
      Integrable (fun V => (∏ a, ind (x a)) * ∏ a, ‖ψ V (x a)‖ ^ 2) (haarSU (Bits N)) := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_const.mul (continuous_finset_prod _ fun a _ => ?_)
    exact (((continuous_apply (x a)).comp hψc).norm).pow 2
  show ∫ V, (∑ y ∈ T, ‖ψ V y‖ ^ 2) ^ j ∂haarSU (Bits N) = _
  simp_rw [hexp]
  rw [integral_finset_sum _ fun x _ => hint x]
  simp_rw [integral_const_mul, hP]
  have hS := S_ind T j
  unfold S at hS
  rw [Finset.prod_div_distrib, ← hS, ← Fin.prod_univ_eq_prod_range (fun i => (2 : ℝ) ^ N + i),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring
