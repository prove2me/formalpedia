-- Prove2me | solution 1 for Formalism.MainNotions.Wire.s59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:15:13.757615+00:00
-- url     : https://prove2.me/submissions/832aca1b-bc45-43a4-a889-8e302a68acb1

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
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_25.hex_05.Thm_Formalism_MainNotions_Closed_of_all
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_19.hex_a1.Thm_Formalism_MainNotions_UnusedSlot33_family_finite_order_holds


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
theorem _root_.solution (𝒞 : FamClass) : Closed 𝒞 fun Fm _ => ∀ x : ℝ, Fm.x1 < x → ∀ i : Fm.Ix x, UnusedSlot33.division_rows_rational_lattice (Fm.D x i) :=
  Closed.of_all fun Fm _ => UnusedSlot33.family_finite_order_holds Fm
end Formalism.MainNotions.Wire
