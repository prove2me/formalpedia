-- Prove2me | solution 1 for MassDataLevelSSteps.EvalVSpec.continuous_uHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:55:45.360283+00:00
-- url     : https://prove2.me/submissions/62010189-fe92-42f8-9cce-e4ed061d78fd

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Theorems.hex_31.hex_19.Thm_PI_VolStabSW_SdUniqW_continuous_singleV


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
namespace MassDataLevelSSteps.EvalVSpec
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : Continuous (uHom v) :=
  (PI.VolStabSW.SdUniqW.continuous_singleV v).add continuous_const
end MassDataLevelSSteps.EvalVSpec
