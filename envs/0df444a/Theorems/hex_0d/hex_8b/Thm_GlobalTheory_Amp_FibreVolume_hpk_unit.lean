-- Prove2me | Theorems.hex_0d.hex_8b.Thm_GlobalTheory_Amp_FibreVolume_hpk_unit
-- name    : GlobalTheory.Amp.FibreVolume.hpk_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:30:49.818166+00:00
-- url     : https://prove2.me/theorems/0d8b61bc-8594-5f0c-bd2c-c96e89dbf53d
-- title:
--   Fibre Volume: hpk unit
-- statement:
--   The Fibre Volume construction uses the hpk unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreVolumeNormalFormStabiliser.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreVolumeNormalFormStabiliser.lean#L20-L21

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentGramNullAndFibreVolumeNormalFormStatement
import Definitions.hex_36.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuousStatement
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberNormalizedInvarianceStatement
import Definitions.hex_a5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlagStatement
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_c7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreVolumeNormalFormStabiliser
import Theorems.hex_b1.hex_6e.Thm_Formalism_FourierDecayAlt_P_B2x2_hpk_unit
import Theorems.hex_38.hex_e1.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_unit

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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.FibreVolume
variable {k r : ℕ}

theorem GlobalTheory.Amp.FibreVolume.hpk_unit : IsUnit (Hpk k r).det := by sorry
