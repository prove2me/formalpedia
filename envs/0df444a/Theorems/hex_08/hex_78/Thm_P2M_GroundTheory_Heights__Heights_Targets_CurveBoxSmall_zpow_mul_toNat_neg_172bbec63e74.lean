-- Prove2me | Theorems.hex_08.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveBoxSmall_zpow_mul_toNat_neg_172bbec63e74
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveBoxSmall_zpow_mul_toNat_neg_172bbec63e74
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:11:29.358103+00:00
-- url     : https://prove2.me/theorems/0878464c-b691-5db0-8c08-f2e930b9fba3
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Box Small zpow mul to Nat neg 172bbec63e74: P2 M Ground Theory Heights  Heights Targets Curve Box Small zpow mul to Nat neg 172bbec63e74
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Box Small zpow mul to Nat neg 172bbec63e74 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Box Small zpow mul to Nat neg 172bbec63e74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxSmall.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveBoxSmall.lean#L10-L15

import Mathlib
import Definitions.hex_07.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxSmall
import Definitions.hex_76.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveOrbitEmbedding
import Definitions.hex_3c.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveBoxSmall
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.Inter

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveBoxSmall_zpow_mul_toNat_neg_172bbec63e74 {F : Type} [Field F] {t : F} (ht : t ≠ 0) (n : ℤ) :
    t ^ n * t ^ (-n).toNat = t ^ n.toNat := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveBoxSmall».«zpow_mul_toNat_neg» := P2M_GroundTheory_Heights__Heights_Targets_CurveBoxSmall_zpow_mul_toNat_neg_172bbec63e74
