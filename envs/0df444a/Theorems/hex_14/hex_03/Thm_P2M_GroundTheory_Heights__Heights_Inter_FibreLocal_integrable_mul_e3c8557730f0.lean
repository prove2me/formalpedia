-- Prove2me | Theorems.hex_14.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_mul_e3c8557730f0
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_mul_e3c8557730f0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:13.927052+00:00
-- url     : https://prove2.me/theorems/1403c865-5252-500c-8961-7d9c63a8b157
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Local integrable mul e3c8557730f0: P2 M Ground Theory Heights  Heights Inter Fibre Local integrable mul e3c8557730f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Local integrable mul e3c8557730f0 construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Local integrable mul e3c8557730f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L47-L51

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.FibreLocal

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_mul_e3c8557730f0 (f : S2 × S2 → ℝ) (hf : Continuous f) :
    Integrable (fun p : S2 × S2 =>
      (1 / 2 : ℝ) * Real.log ((1 - inner ℝ (p.1 : E3) (p.2 : E3)) / 2) * f p)
      (sphereMeasure.prod sphereMeasure) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreLocal».«integrable_mul» := P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_integrable_mul_e3c8557730f0
