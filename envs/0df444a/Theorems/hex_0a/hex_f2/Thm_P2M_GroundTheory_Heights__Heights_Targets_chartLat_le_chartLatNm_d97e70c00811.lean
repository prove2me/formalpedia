-- Prove2me | Theorems.hex_0a.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_Targets_chartLat_le_chartLatNm_d97e70c00811
-- name    : P2M_GroundTheory_Heights__Heights_Targets_chartLat_le_chartLatNm_d97e70c00811
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:45:55.069481+00:00
-- url     : https://prove2.me/theorems/0af22335-0b98-51ac-839e-ad6b1975d73b
-- title:
--   P2 M Ground Theory Heights  Heights Targets chart Lat le chart Lat Nm d97e70c00811: P2 M Ground Theory Heights  Heights Targets chart Lat le chart Lat Nm d97e70c00811
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets chart Lat le chart Lat Nm d97e70c00811 construction uses the P2 M Ground Theory Heights  Heights Targets chart Lat le chart Lat Nm d97e70c00811 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PMoriwakiBigCurve.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PMoriwakiBigCurve.lean#L11-L13

import Mathlib
import Definitions.hex_da.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMoriwakiBigCurve
import Definitions.hex_49.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveCountLower
import Definitions.hex_3a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallPacking
import Definitions.hex_12.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PMoriwakiBigCurve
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter

theorem P2M_GroundTheory_Heights__Heights_Targets_chartLat_le_chartLatNm_d97e70c00811 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) : chartLat y a τ ≤ chartLatNm y a τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«chartLat_le_chartLatNm» := P2M_GroundTheory_Heights__Heights_Targets_chartLat_le_chartLatNm_d97e70c00811
