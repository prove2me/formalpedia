-- Prove2me | Theorems.hex_2a.hex_46.Thm_GlobalTheory_KerWtStep_half_cast
-- name    : GlobalTheory.KerWtStep.half_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:21:42.942769+00:00
-- url     : https://prove2.me/theorems/2a460751-ab45-5bfa-9076-4e1fa8a15a01
-- title:
--   Ker Wt Step: half cast
-- statement:
--   The Ker Wt Step construction uses the half cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueWeightConsecutiveStepsPartition.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueWeightConsecutiveStepsPartition.lean#L14-L22

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetLL
import Definitions.hex_38.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueWeightConsecutiveStepsPartition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.KerJ NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.KerWtStep
open Formalism.MainNotions.GL3Columns

theorem GlobalTheory.KerWtStep.half_cast (R : Ranks) (j : ℕ) :
    (((j * (R.t + 1) / 2 : ℕ) : ℤ) : ℚ) = (j : ℚ) * ((R.t : ℚ) + 1) / 2 := by sorry
