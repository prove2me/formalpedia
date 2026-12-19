-- Prove2me | solution 1 for CrystallineSemistableComparison.bcr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:58:27.840935+00:00
-- url     : https://prove2.me/submissions/951f81bb-214e-4e54-831e-e3f834bb3680

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Theorems.hex_d8.hex_46.Thm_CrystallineSemistableComparison_iotaB_acris
import Theorems.hex_8f.hex_7e.Thm_CrystallineSemistableComparison_linv_mem_range
import Theorems.hex_25.hex_58.Thm_CrystallineSemistableComparison_tinv_mem_range
import Theorems.hex_a8.hex_5a.Thm_CrystallineSemistableComparison_range_le_bcr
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
theorem _root_.solution : Bcr l = (ιB).range := by
  refine le_antisymm (Subring.closure_le.2 ?_) range_le_bcr
  rintro x (⟨a, rfl⟩ | rfl | rfl)
  · exact ⟨_, iotaB_acris a⟩
  · exact linv_mem_range
  · exact tinv_mem_range
end CrystallineSemistableComparison
