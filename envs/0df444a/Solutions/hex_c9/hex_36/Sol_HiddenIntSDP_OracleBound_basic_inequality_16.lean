-- Prove2me | solution 1 for HiddenIntSDP.OracleBound.basic_inequality_16
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:13:46.536577+00:00
-- url     : https://prove2.me/submissions/a4089498-10a6-450a-be61-18c4de7e8256

import Definitions.hex_4e.hex_75.Def_HiddenIntSDP_OracleBound_Proof

open HiddenIntSDP.OracleBound

namespace HiddenIntSDPAux

theorem ystar_feasible {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig) :
    SDPFeasible n k (Ystar sig) := by
  classical
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j
    have h2 : ∑ i, (if sig j = sig i then (1 : ℝ) else 0) = n / k := by
      rw [Finset.sum_boole]
      have hb := hbal (sig j)
      have hf : (Finset.univ.filter fun i => sig j = sig i) =
          Finset.univ.filter (fun i => sig i = sig j) := by
        ext i; simp [eq_comm]
      rw [hf, eq_div_iff hk0]
      exact_mod_cast hb
    simpa [Matrix.mulVec, dotProduct, Ystar] using h2
  · intro i
    simp [Ystar]
  · have h : Ystar sig = Fstar sig * (Fstar sig).conjTranspose := by
      ext i j
      simp [Matrix.mul_apply, Fstar, Ystar]
    rw [h]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · intro i j
    unfold Ystar
    split_ifs <;> norm_num

end HiddenIntSDPAux

theorem solution {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (mu : Fin k → EuclideanSpace ℝ (Fin d))
    (sig : Fin n → Fin k) (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ)
    (hY : IsSDPOpt n k (distMat (fun i => mu (sig i) + g i)) Y) :
    0 ≤ -(1 / 2 : ℝ) * frob (Y - Ystar sig) (distMat (fun i => mu (sig i) + g i)) ∧
      -(1 / 2 : ℝ) * frob (Y - Ystar sig) (distMat (fun i => mu (sig i) + g i)) =
        S1 sig g Y + S2 sig g Y + 2 * S3 mu sig g Y + S4 mu sig Y := by
  classical
  obtain ⟨hYf, hopt⟩ := hY
  have hYs := HiddenIntSDPAux.ystar_feasible hk sig hbal
  have hsub : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      frob (Y - Ystar sig) A = frob Y A - frob (Ystar sig) A := by
    intro A
    unfold frob
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  refine ⟨?_, ?_⟩
  · have := hopt _ hYs
    rw [hsub]
    linarith
  have hsymOf : ∀ Z : Matrix (Fin n) (Fin n) ℝ, SDPFeasible n k Z → ∀ i j, Z i j = Z j i := by
    intro Z hZ i j
    have := hZ.2.2.1.isHermitian.apply j i
    simpa using this
  have hsym : ∀ i j, (Y - Ystar sig) i j = (Y - Ystar sig) j i := by
    intro i j
    rw [Matrix.sub_apply, Matrix.sub_apply, hsymOf Y hYf i j, hsymOf _ hYs i j]
  have hrowOf : ∀ Z : Matrix (Fin n) (Fin n) ℝ, SDPFeasible n k Z → ∀ i, ∑ j, Z i j = n / k := by
    intro Z hZ i
    have := congrFun hZ.1 i
    simpa [Matrix.mulVec, dotProduct] using this
  have hrow : ∀ i, ∑ j, (Y - Ystar sig) i j = 0 := by
    intro i
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hrowOf Y hYf i, hrowOf _ hYs i, sub_self]
  have hGG : ∀ i j, (Gmat g * (Gmat g).transpose) i j = inner ℝ (g i) (g j) := by
    intro i j
    simp [Matrix.mul_apply, Gmat, PiLp.inner_apply, mul_comm]
  have hG : ∀ i j, (Gmat g * (EH mu sig).transpose) i j = inner ℝ (mu (sig j)) (g i) := by
    intro i j
    simp [Matrix.mul_apply, Gmat, EH, PiLp.inner_apply]
  have hE : ∀ i j, (EH mu sig * (EH mu sig).transpose) i j =
      inner ℝ (mu (sig i)) (mu (sig j)) := by
    intro i j
    simp [Matrix.mul_apply, EH, PiLp.inner_apply, mul_comm]
  have hS12 : S1 sig g Y + S2 sig g Y =
      ∑ i, ∑ j, (Y - Ystar sig) i j * inner ℝ (g i) (g j) := by
    unfold S1 S2
    dsimp only
    unfold frob
    simp only [← hGG, ← Finset.sum_add_distrib, ← mul_add, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS3 : S3 mu sig g Y = ∑ i, ∑ j, (Y - Ystar sig) i j * inner ℝ (mu (sig j)) (g i) := by
    unfold S3 frob
    simp only [hG]
  have hS4 : S4 mu sig Y =
      ∑ i, ∑ j, (Y - Ystar sig) i j * inner ℝ (mu (sig i)) (mu (sig j)) := by
    unfold S4 frob
    simp only [hE]
  rw [hS12, hS3, hS4]
  unfold frob distMat
  generalize Y - Ystar sig = M at hsym hrow ⊢
  have hin : ∀ i j, M i j * ‖(mu (sig i) + g i) - (mu (sig j) + g j)‖ ^ 2 =
      ‖mu (sig i) + g i‖ ^ 2 * M i j + ‖mu (sig j) + g j‖ ^ 2 * M i j -
        2 * (M i j * inner ℝ (g i) (g j) + M i j * inner ℝ (mu (sig j)) (g i) +
          M j i * inner ℝ (mu (sig i)) (g j) + M i j * inner ℝ (mu (sig i)) (mu (sig j))) := by
    intro i j
    rw [norm_sub_sq_real, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (mu (sig j)) (g i), hsym j i]
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hin i j))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have z2 : ∑ i, ∑ j, ‖mu (sig j) + g j‖ ^ 2 * M i j = 0 := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, ‖mu (sig j) + g j‖ ^ 2 * M i j = ‖mu (sig j) + g j‖ ^ 2 * ∑ i, M j i := by
      intro j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hsym i j]
    simp only [this, hrow, mul_zero, Finset.sum_const_zero]
  have z3 : ∑ i, ∑ j, M j i * inner ℝ (mu (sig i)) (g j) =
      ∑ i, ∑ j, M i j * inner ℝ (mu (sig j)) (g i) := Finset.sum_comm
  simp only [hrow, mul_zero, Finset.sum_const_zero] 
  rw [z2, z3]
  ring
