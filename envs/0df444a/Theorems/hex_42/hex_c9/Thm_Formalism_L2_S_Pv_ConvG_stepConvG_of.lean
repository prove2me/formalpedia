-- Prove2me | Theorems.hex_42.hex_c9.Thm_Formalism_L2_S_Pv_ConvG_stepConvG_of
-- name    : Formalism.L2.S.Pv.ConvG.stepConvG_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:18:01.209286+00:00
-- url     : https://prove2.me/theorems/42c97bbb-77bf-5cf5-a9c6-d3d9316674bb
-- title:
--   Conv G: step Conv G of
-- statement:
--   The Conv G construction uses the step Conv G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ConvGG.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ConvGG.lean#L81-L84

import Mathlib
import Definitions.hex_d3.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGOne
import Definitions.hex_f5.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ConvG
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.S.Pv.ConvG.stepConvG_of (hB : LocQuadGG_G) (hC : LocQuad1_G) : StepConvG := by sorry
