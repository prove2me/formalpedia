-- Prove2me | solution 1 for Formalism.MainNotions.Wire.log_X_lower_family_of_theorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:14:39.163743+00:00
-- url     : https://prove2.me/submissions/794a3a56-2797-41f0-aa1b-3aeb7311963e

import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_84.hex_c9.Def_Formalism_SharpRestriction_GlobalSchurBounds_PropositionTwoFiveFamilyOfAdmitted
import Definitions.hex_6f.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_Imports
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_01.hex_12.Def_Formalism_SharpRestriction_SmoothDesignExistence_AtMostOneExceptionalRealCharacter
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLd
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Theorems.hex_dc.hex_c8.Thm_Formalism_MainNotions_ShortIntervalPrimes_log_X_lower_of_corollary_five_six
import Theorems.hex_4e.hex_63.Thm_Formalism_MainNotions_StandardLattice_division_level_prime_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Wire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk Formalism.L2.GlobalTheoryTheory
namespace Formalism.MainNotions.Wire
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h2b : flipTwoThree.fam0 Fm StandardLattice.MassRatio₂) (h2v : flipTwoThree.fam0 Fm StandardLattice.BaseVolumeEqualsMass)
    (h3 : flipTwoThree.fam0 Fm StandardLattice.SigmaDegreeTwoSidedBoundOfGap) : ShortIntervalPrimes.proportionalityInputFamily Fm :=
  ShortIntervalPrimes.log_X_lower_of_corollary_five_six Fm (StandardLattice.division_level_prime_family Fm h2b h2v h3)
end Formalism.MainNotions.Wire
