-- Prove2me | Theorems.hex_42.hex_cb.Thm_GlobalTheory_AlgChart_jacMat_res
-- name    : GlobalTheory.AlgChart.jacMat_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:20:56.216566+00:00
-- url     : https://prove2.me/theorems/42cb14dc-9e19-5587-bbed-2b74445aa3e5
-- title:
--   Alg Chart: jac Mat res
-- statement:
--   The Alg Chart construction uses the jac Mat res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetJacMatCoordsEqTransitionJacobianDet.lean#L262-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DetJacMatCoordsEqTransitionJacobianDet.lean#L262-L269

import Mathlib
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicSections
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open CxPts
open GlobalTheory.AlgChart
variable {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ} (c c' : AlgChart p σ D)

theorem GlobalTheory.AlgChart.jacMat_res {W W' : Y.Opens} (h : W' ≤ W) (f : Fin D → Γ(Y, W)) {y : CxPts p σ}
    (hy : y ∈ c.e.source) (hW : y ∈ ptsIn p σ W') :
    c.jacMat (fun a => resG Y h (f a)) y = c.jacMat f y := by sorry
