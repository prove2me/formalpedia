-- Prove2me | Theorems.hex_15.hex_da.Thm_GlobalTheory_HyperbolicCusp_map_transvMat
-- name    : GlobalTheory.HyperbolicCusp.map_transvMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:05:31.404161+00:00
-- url     : https://prove2.me/theorems/15da5548-b74a-5039-b667-8f0f485f0686
-- title:
--   Hyperbolic Cusp: map transv Mat
-- statement:
--   The Hyperbolic Cusp construction uses the map transv Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HyperbolicFlagDataBasePoint.lean#L294-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HyperbolicFlagDataBasePoint.lean#L294-L303

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_5d.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_NstatementHypsConsistent
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries (E4)
open GlobalTheory
open GlobalTheory.HyperbolicCusp
noncomputable section

theorem GlobalTheory.HyperbolicCusp.map_transvMat (v : Fin 2 → E4) (b : E4) (τ : flagData.Ψ) :
    (transvMat flagData.Gm v ((flagData.m : E4) * b * flagData.κ0)).map τ.1 =
      flagData.flowMat v τ (((3 : ℝ) : ℂ) * τ.1 b) := by sorry
