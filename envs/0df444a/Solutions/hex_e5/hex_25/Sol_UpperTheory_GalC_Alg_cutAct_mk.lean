-- Prove2me | solution 1 for UpperTheory.GalC.Alg.cutAct_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:22:10.50361+00:00
-- url     : https://prove2.me/submissions/7da3b052-e3af-4ada-b676-38c5ba3dd780

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
omit [IsDomain O]
namespace UpperTheory.GalC.Alg
theorem _root_.solution (f : T) (m : M) : cutAct T act S (resT T S f) ((outM T act S).mkQ m) = (outM T act S).mkQ (act f m) := by
  show desc T act S (act (Function.surjInv (resT_surj T S) _)) (act_comm T act _) _ = _
  rw [desc_congr T act S (Function.surjInv_eq (resT_surj T S) _), desc_mk]
end UpperTheory.GalC.Alg
