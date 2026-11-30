-- Prove2me | solution 1 for Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.matQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:00:14.703199+00:00
-- url     : https://prove2.me/submissions/ae0b24ec-ebac-4d5f-aeaf-2d61f6d91d94

import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
import Theorems.hex_76.hex_28.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_matQ_mk
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TypePrimeCongruences Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
namespace Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
theorem _root_.solution (A B : Matrix (Fin R.r) (Fin R.r) (N.O i)) (w : KOr N i) :
    matQ N (A * B) w = matQ N A (matQ N B w) := by
  induction w using Submodule.Quotient.induction_on with
  | H u => rw [matQ_mk, matQ_mk, matQ_mk, Matrix.map_mul, Matrix.mulVec_mulVec]
end Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
