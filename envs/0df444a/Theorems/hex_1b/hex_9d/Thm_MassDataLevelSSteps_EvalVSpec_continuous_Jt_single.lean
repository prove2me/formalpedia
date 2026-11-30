-- Prove2me | Theorems.hex_1b.hex_9d.Thm_MassDataLevelSSteps_EvalVSpec_continuous_Jt_single
-- name    : MassDataLevelSSteps.EvalVSpec.continuous_Jt_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:52:46.34413+00:00
-- url     : https://prove2.me/theorems/1b9de10b-9b7b-5ef1-927c-cefa58c05698
-- title:
--   Eval VSpec: continuous Jt single
-- statement:
--   The Eval VSpec construction uses the continuous Jt single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean#L264-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean#L264-L285

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open MassDataLevelSSteps.EvalVSpec
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
open Formalism.MainNotions.S (AutInst)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem MassDataLevelSSteps.EvalVSpec.continuous_Jt_single (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (EvalVW.Jt (E := E) (singleL v)) := by sorry
