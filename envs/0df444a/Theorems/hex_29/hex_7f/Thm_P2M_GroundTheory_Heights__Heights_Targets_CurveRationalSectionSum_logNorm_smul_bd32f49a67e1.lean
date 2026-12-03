-- Prove2me | Theorems.hex_29.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_logNorm_smul_bd32f49a67e1
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_logNorm_smul_bd32f49a67e1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:48.592001+00:00
-- url     : https://prove2.me/theorems/297fcc7d-52b4-5a55-8a8b-174a583c7347
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum log Norm smul bd32f49a67e1: P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum log Norm smul bd32f49a67e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum log Norm smul bd32f49a67e1 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum log Norm smul bd32f49a67e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveRatSectionSum.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveRatSectionSum.lean#L26-L36

import Mathlib
import Definitions.hex_d9.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveRatSectionSum
import Definitions.hex_f4.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFormNonvanishing
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_b4.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PWWArithVar
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_37.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveRatSectionSum
import Theorems.hex_b2.hex_47.Thm_P2M_GroundTheory_Heights__Heights_PointArithIntersection_logNorm_smul_6dcf290a87aa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveRationalSectionSum
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_logNorm_smul_bd32f49a67e1 {X : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {s : MRing ι} {a : K → ℕ} (hXa : ∀ k, X.a k = a k)
    (hs : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog s a) (c : K → ℂ) (z : (Σ k, ι k) → ℂ) (hc : ∀ k, c k ≠ 0) :
    logNorm X s (fun p => c p.1 * z p) = logNorm X s z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveRationalSectionSum».«logNorm_smul» := P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_logNorm_smul_bd32f49a67e1
