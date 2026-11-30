-- Prove2me | solution 1 for UpperTheory.GalC.Alg.desc_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:33:58.76969+00:00
-- url     : https://prove2.me/submissions/cf6b7c87-2aa4-403a-b704-2ff2b6e72215

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_e5.hex_25.Thm_UpperTheory_GalC_Alg_cutAct_mk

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
theorem _root_.solution (β : Module.End O M) (h : ∀ f : T, β * act f = act f * β) (b : cutT T S) :
    desc T act S β h * cutAct T act S b = cutAct T act S b * desc T act S β h := by
  obtain ⟨f, rfl⟩ := resT_surj T S b
  refine LinearMap.ext fun u => ?_
  obtain ⟨m, rfl⟩ := (outM T act S).mkQ_surjective u
  rw [Module.End.mul_apply, Module.End.mul_apply, cutAct_mk, desc_mk, desc_mk, cutAct_mk, ← Module.End.mul_apply, h f,
    Module.End.mul_apply]
end UpperTheory.GalC.Alg
