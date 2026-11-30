-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PhGram.gram_sum_first_variable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:52:05.020017+00:00
-- url     : https://prove2.me/submissions/864eaeee-a8d7-49f7-a974-c6107832f6eb

import Mathlib
import Definitions.hex_61.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_IntegralSubst
import Definitions.hex_86.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_HasSubstGood
import Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
import Definitions.hex_7e.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_OrthogonalSplitPolarizationVanishes
import Definitions.hex_31.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSubstitutionIntegral_Expand
import Theorems.hex_38.hex_e3.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_sumFirst_of
import Theorems.hex_a9.hex_50.Thm_PI_UnitaryGroupMassFormula_PhGram_sumFirst_of
import Theorems.hex_0f.hex_7d.Thm_PI_UnitaryGroupMassFormula_PhGram_biaddSub
import Theorems.hex_57.hex_ff.Thm_PI_UnitaryGroupMassFormula_PhGram_goodAdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PhGram
namespace PI.UnitaryGroupMassFormula.PhGram
theorem _root_.solution : SumFirst := sumFirst_of goodAdd biaddSub
end PI.UnitaryGroupMassFormula.PhGram
