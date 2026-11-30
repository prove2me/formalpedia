-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.lead_unitary_diag
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T06:41:54.702997+00:00
-- url     : https://prove2.me/submissions/46007633-b52d-4273-9a65-e41fecd17a02

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_3b.hex_fa.Def_Lemmata_GeneralBFact_Imports
import Definitions.hex_67.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CBinet
import Theorems.hex_fe.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_S7_det_mul_eq_sum_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution {U : Matrix (Fin n) (Fin n) ℂ} (d : Fin n → ℂ) (i : ℕ) (hi : i ≤ n) :
    lead i (U * Matrix.diagonal d * Uᴴ) =
      ∑ J : {J : Finset (Fin n) // J.card = i},
        ((‖(U.submatrix (Fin.castLE hi) (J.1.orderEmbOfFin J.2)).det‖ ^ 2 : ℝ) : ℂ) * ∏ j ∈ J.1, d j := by
  unfold lead
  rw [dif_pos hi]
  have hsub : (U * Matrix.diagonal d * Uᴴ).submatrix (Fin.castLE hi) (Fin.castLE hi) =
      (U.submatrix (Fin.castLE hi) id * Matrix.diagonal d) * (U.submatrix (Fin.castLE hi) id)ᴴ := by
    ext a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hsub, det_mul_eq_sum_submatrix]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h1 : (U.submatrix (Fin.castLE hi) id * Matrix.diagonal d).submatrix id (J.1.orderEmbOfFin J.2) =
      U.submatrix (Fin.castLE hi) (J.1.orderEmbOfFin J.2) *
        Matrix.diagonal (fun a => d (J.1.orderEmbOfFin J.2 a)) := by
    ext a b
    simp [Matrix.mul_diagonal]
  have h2 : (U.submatrix (Fin.castLE hi) id)ᴴ.submatrix (J.1.orderEmbOfFin J.2) id =
      (U.submatrix (Fin.castLE hi) (J.1.orderEmbOfFin J.2))ᴴ := by
    ext a b
    simp [Matrix.conjTranspose_apply]
  have hp : ∏ a, d (J.1.orderEmbOfFin J.2 a) = ∏ j ∈ J.1, d j := by
    calc ∏ a, d (J.1.orderEmbOfFin J.2 a)
        = ∏ j ∈ univ.map (J.1.orderEmbOfFin J.2).toEmbedding, d j := (Finset.prod_map _ _ _).symm
      _ = ∏ j ∈ J.1, d j := by rw [Finset.map_orderEmbOfFin_univ]
  have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_conjTranspose, hp, hn]
  ring
end ReciprocityTheory.ChartRestriction.DS.S7
