-- Prove2me | Theorems.hex_3e.hex_b7.Thm_GlobalTheory_Up_OrbitInterpolation_rpow_le_weight
-- name    : GlobalTheory.Up.OrbitInterpolation.rpow_le_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:10:45.301737+00:00
-- url     : https://prove2.me/theorems/3eb7ec98-0dff-54bd-b9db-32a2a8bdc6d2
-- title:
--   Orbit Interpolation: rpow le weight
-- statement:
--   The Orbit Interpolation construction uses the rpow le weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SumRangeBlocks.lean#L216-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SumRangeBlocks.lean#L216-L226

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DminCptEq
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_a5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLeNormDev
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KaFrameOfDelta
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnOfCharts
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Definitions.hex_9e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SumRangeBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.OrbitInterpolation
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.Up.OrbitInterpolation.rpow_le_weight {r : ℕ} {X : Data E r} {G : Subgroup (GL (Fin r) E)} {x0 : Frame X.Ψ r}
    (h0 : IsOrth X x0) (hG : ∀ γ ∈ G, IsUStab X.Gm X.Λ γ) {k ε C δ : ℝ} (hδ : 0 < δ)
    {ψ : Frame X.Ψ r → ℝ} (hψ : IsPole X G x0 k ε C δ ψ) {g : GL (Fin r) E} (hg : g ∈ G)
    {z : V (nd X)} (hz : z ∈ OmF X (lact g x0)) (hle : rhF X (lact g x0) z ≤ ε) :
    (rhF X (lact g x0) z + δ) ^ (-(dimX X : ℝ)) ≤ Real.exp C * Real.exp (-ψ (cpt X (lact g x0) z)) := by sorry
