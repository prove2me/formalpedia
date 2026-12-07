-- Prove2me | solution 2 for GlobalTheory.Amp.DegConv.continuous_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:51.759908+00:00
-- url     : https://prove2.me/submissions/6ced340d-592b-4b2c-a928-debd7d099d83

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_6b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DyadicSummationWithDecayStatement
import Definitions.hex_15.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberMulLeadingMinorLeTwoPowStatement
import Definitions.hex_9b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymmStatement
import Definitions.hex_36.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuousStatement
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplificationDegenerateSidePieceBoundStatement
import Definitions.hex_7e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsGramNumberLeMajorantLengthsStatement
import Definitions.hex_59.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagGramNumberNormalizedIndicatorStatement
import Definitions.hex_cd.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableAndNormAmplitudeLeOfPairingsStatement
import Definitions.hex_a2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeDegenerateOperatorNormLeRealPlace
import Theorems.hex_98.hex_d1.Thm_GlobalTheory_Amp_OnePiece_continuous_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.DegConv
variable {k r : ℕ}
theorem solution (a : Mat k r) : Continuous (conjM a : Mt k r → Mt k r) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
