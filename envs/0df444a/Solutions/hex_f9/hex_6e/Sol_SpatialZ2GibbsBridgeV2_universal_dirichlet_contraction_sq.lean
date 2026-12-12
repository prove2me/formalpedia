-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.universal_dirichlet_contraction_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:57:25.938117+00:00
-- url     : https://prove2.me/submissions/033330d3-f9ae-4659-a64c-bbd19a475d92

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_84.hex_6d.Thm_SpatialZ2GibbsBridgeV2_dirichlet_quadratic_contraction
import Theorems.hex_62.hex_a4.Thm_SpatialZ2GibbsBridgeV2_dot_congr_right
import Theorems.hex_24.hex_49.Thm_SpatialZ2GibbsBridgeV2_dot_matVec_symm
import Theorems.hex_62.hex_88.Thm_SpatialZ2GibbsBridgeV2_sumRange_congr
import Theorems.hex_2f.hex_a3.Thm_SpatialZ2GibbsBridgeV2_sumRange_le
import Theorems.hex_5f.hex_27.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_left
import Theorems.hex_91.hex_bd.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_right
import Theorems.hex_b3.hex_4c.Thm_SpatialZ2GibbsBridgeV2_sumRange_nonneg
import Theorems.hex_0e.hex_29.Thm_SpatialZ2GibbsBridgeV2_sumRange_swap

open SpatialZ2GibbsBridgeV2

theorem solution (d : Nat) (M : Nat → Nat → Int)
    (hSym : ∀ i j, M i j = M j i) (hNonneg : ∀ i j, i < d → j < d → 0 ≤ M i j)
    (om v : Nat → Int) (R : Int) (hR : 0 ≤ R) (hOmPos : ∀ i, i < d → 0 ≤ om i)
    (hRow : ∀ i, i < d → matVec d M om i ≤ R * om i) :
    normSq d (matVec d M (fun i => om i * v i)) ≤ R * R * normSq d (fun i => om i * v i) := by
  let M2 := matMul d M M
  have hSym2 : ∀ i j, M2 i j = M2 j i := by
    intro i j
    simp only [M2, matMul]
    apply sumRange_congr; intro k _
    rw [hSym i k, hSym k j, Int.mul_comm (M k i) (M j k)]
  have hNonneg2 : ∀ i j, i < d → j < d → 0 ≤ M2 i j := by
    intro i j hi hj
    apply sumRange_nonneg; intro k hk
    exact Int.mul_nonneg (hNonneg i k hi hk) (hNonneg k j hk hj)
  have hRow2 : ∀ i, i < d → matVec d M2 om i ≤ (R * R) * om i := by
    intro i hi
    simp only [M2, matVec, matMul]
    have hSwap : sumRange d (fun k => sumRange d (fun j => M i j * M j k) * om k) =
        sumRange d (fun j => M i j * matVec d M om j) := by
      calc
        sumRange d (fun k => sumRange d (fun j => M i j * M j k) * om k)
            = sumRange d (fun k => sumRange d (fun j => (M i j * M j k) * om k)) := by
              apply sumRange_congr; intro k _
              exact (sumRange_mul_right d (om k) (fun j => M i j * M j k)).symm
        _ = sumRange d (fun j => sumRange d (fun k => (M i j * M j k) * om k)) := sumRange_swap d d _
        _ = sumRange d (fun j => M i j * sumRange d (fun k => M j k * om k)) := by
              apply sumRange_congr; intro j _
              rw [← sumRange_mul_left]
              apply sumRange_congr; intro k _
              exact Int.mul_assoc (M i j) (M j k) (om k)
    rw [hSwap]
    have hStep1 : sumRange d (fun j => M i j * matVec d M om j) ≤
        sumRange d (fun j => M i j * (R * om j)) := by
      apply sumRange_le; intro j hj
      exact Int.mul_le_mul_of_nonneg_left (hRow j hj) (hNonneg i j hi hj)
    have hPull : sumRange d (fun j => M i j * (R * om j)) = R * matVec d M om i := by
      simp only [matVec]
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro j _
      rw [Int.mul_comm (M i j) (R * om j), Int.mul_assoc R (om j) (M i j),
          Int.mul_comm (om j) (M i j)]
    have hStep2 : R * matVec d M om i ≤ R * (R * om i) :=
      Int.mul_le_mul_of_nonneg_left (hRow i hi) hR
    rw [← Int.mul_assoc R R (om i)] at hStep2
    exact Int.le_trans hStep1 (hPull ▸ hStep2)
  have hQuad := dirichlet_quadratic_contraction d M2 hSym2 hNonneg2 om v (R * R) hOmPos hRow2
  have hNormEq : normSq d (matVec d M (fun i => om i * v i)) =
      dot d (fun i => om i * v i) (matVec d M2 (fun j => om j * v j)) := by
    have h1 := dot_matVec_symm d M hSym (fun i => om i * v i) (matVec d M (fun i => om i * v i))
    simp only [normSq] at h1 ⊢
    rw [← h1]
    apply dot_congr_right
    intro i _
    simp only [M2, matVec, matMul]
    calc
      sumRange d (fun j => M i j * sumRange d (fun k => M j k * (om k * v k)))
          = sumRange d (fun j => sumRange d (fun k => M i j * (M j k * (om k * v k)))) := by
            apply sumRange_congr; intro j _
            exact (sumRange_mul_left d (M i j) _).symm
      _ = sumRange d (fun k => sumRange d (fun j => (M i j * M j k) * (om k * v k))) := by
            rw [sumRange_swap]
            apply sumRange_congr; intro k _; apply sumRange_congr; intro j _
            exact (Int.mul_assoc (M i j) (M j k) (om k * v k)).symm
      _ = sumRange d (fun k => sumRange d (fun j => M i j * M j k) * (om k * v k)) := by
            apply sumRange_congr; intro k _
            exact sumRange_mul_right d (om k * v k) (fun j => M i j * M j k)
  rw [hNormEq]
  exact hQuad
