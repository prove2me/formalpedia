-- Prove2me | Theorems.hex_25.hex_3d.Thm_Formalism_IndefR_Eqv_G5_numField_hos_countable
-- name    : Formalism.IndefR.Eqv.G5.numField_hos_countable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:07:05.679552+00:00
-- url     : https://prove2.me/theorems/253d7cd7-3033-5b09-8a6e-5c78e9cd7dad
-- title:
--   G5: num Field hos countable
-- statement:
--   The G5 construction uses the num Field hos countable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NumFieldHosCountable.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NumFieldHosCountable.lean#L18-L27

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal RestrictedProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable (F : Type) [Field F] [NumberField F]

theorem Formalism.IndefR.Eqv.G5.numField_hos_countable : Countable (HeightOneSpectrum (𝓞 F)) := by sorry
