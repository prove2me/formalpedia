-- Prove2me | solution 1 for GlobalTheory.ThetaBound.diagonal_pointwiseNormSq_le_l2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:00.025207+00:00
-- url     : https://prove2.me/submissions/6df9510e-4b2d-4725-9576-6a0ffc94ef74

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupLeL2PrincipalTorus
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_64.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormSqPullbackTensorEqProd
import Theorems.hex_1b.hex_2f.Thm_GlobalTheory_ThetaBound_pointwiseNormSq_le_l2_of_firstMinimum
import Theorems.hex_ea.hex_3e.Thm_GlobalTheory_ThetaBound_col_mem_Sec
import Theorems.hex_ff.hex_cc.Thm_GlobalTheory_ThetaBound_oneColumn_pointwiseNorm_eq_torus
import Theorems.hex_fe.hex_36.Thm_GlobalTheory_ThetaBound_oneColumn_l2Norm_eq_torus
import Theorems.hex_9e.hex_62.Thm_GlobalTheory_sup_le_l2_principal_torus
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory
open GlobalTheory.ThetaBound
open TensorLat
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.ThetaBound
theorem _root_.solution (X : PT E) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1)
    {lam : ℝ} (hlam : 0 < lam) (hmin : ∀ x ∈ X.L, x ≠ 0 → lam ≤ ‖x‖) (x : Vsp X.dim) :
    X.ptN2 1 s (fun _ => x) ≤ (Real.sqrt 2 * (1 + 4 * Real.sqrt (2 * Fintype.card (Idx X.dim)) /
      (Real.sqrt Real.pi * lam)) ^ Fintype.card (Idx X.dim)) ^ 2 * X.l2 1 s := by
  rw [← oneColumn_pointwiseNorm_eq_torus, ← oneColumn_l2Norm_eq_torus]
  exact pointwiseNormSq_le_l2_of_firstMinimum sup_le_l2_principal_torus (gtOf X 1) (col_mem_Sec X hs) hlam hmin x
end GlobalTheory.ThetaBound
