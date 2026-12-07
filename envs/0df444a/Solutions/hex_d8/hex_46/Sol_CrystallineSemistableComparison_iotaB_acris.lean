-- Prove2me | solution 1 for CrystallineSemistableComparison.iotaB_acris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:12:08.553899+00:00
-- url     : https://prove2.me/submissions/48acf1fa-2cb7-4e4b-ba2d-73b3624a5658

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
local notation "ιB" => ACris.iotaB (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one
set_option maxHeartbeats 1600000
namespace CrystallineSemistableComparison
theorem _root_.solution (a : ACris.ACris ℂ_[l] l) :
    ιB (algebraMap (ACris.BCrisPlus ℂ_[l] l) (ACris.BCris (untilt_epsilon (p := l)))
      (algebraMap (ACris.ACris ℂ_[l] l) (ACris.BCrisPlus ℂ_[l] l) a)) = iC l a :=
  (ACris.iotaB_algebraMap _ _ _).trans (congrArg _ (ACris.iotaPlus_algebraMap a))
end CrystallineSemistableComparison
