-- Prove2me | solution 1 for GlobalTheory.T.topDegreeFormCoeff_prod_det_hermitianSquare_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:47:49.649546+00:00
-- url     : https://prove2.me/submissions/66dbc379-6a0f-43d1-a010-a17c415fe355

import Mathlib
import Definitions.hex_d9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonne
import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_08.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonneStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_99.hex_1d.Thm_GlobalTheory_PointFormSign_topCoeff_prod_det_sqPoly_pow_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {κ : Type} [Fintype κ] (m r e : κ → ℕ) (T : ∀ t, V n →ₗ[ℂ] Matrix (Fin (m t)) (Fin (r t)) ℂ),
    0 ≤ topCoeff (∏ t, (sqPoly (T t)).det ^ e t) := by
  first | exact @GlobalTheory.PointFormSign.topCoeff_prod_det_sqPoly_pow_nonneg | exact GlobalTheory.PointFormSign.topCoeff_prod_det_sqPoly_pow_nonneg | (intros; apply GlobalTheory.PointFormSign.topCoeff_prod_det_sqPoly_pow_nonneg <;> assumption)
end _root_.GlobalTheory.T
