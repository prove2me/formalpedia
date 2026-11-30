-- Prove2me | Theorems.hex_46.hex_5f.Thm_GlobalTheory_DSSU_measurableSpace_SUJ_eq
-- name    : GlobalTheory.DSSU.measurableSpace_SUJ_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:28:53.676506+00:00
-- url     : https://prove2.me/theorems/465fa287-0203-50c7-ba94-9c7c6699dd61
-- title:
--   DSSU: measurable Space SUJ eq
-- statement:
--   The DSSU construction uses the measurable Space SUJ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L185-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L185-L187

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DSSU
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [instance] Fam.nacg Fam.ips

theorem GlobalTheory.DSSU.measurableSpace_SUJ_eq (ε : Fin n → Bool) :
    (inferInstance : MeasurableSpace (SUJ ε)) = Formalism.MainNotions.BridgeLocGrowth.instMeasurableSpaceSUJ ε := by sorry
