-- Prove2me | solution 1 for UpperTheory.GalC.Alg.eig_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:34:01.264721+00:00
-- url     : https://prove2.me/submissions/ff625a41-90ef-42c2-884a-123d535aaa6a

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_9e.hex_7a.Thm_UpperTheory_GalC_Alg_qK_mem
import Theorems.hex_c6.hex_c2.Thm_UpperTheory_GalC_Alg_qK_inj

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
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
namespace UpperTheory.GalC.Alg
theorem _root_.solution (x : S) (h : heckeEig T act x.1 ≠ ⊥) : heckeEig (cutT T S) (cutAct T act S) x ≠ ⊥ := by
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 h
  exact (Submodule.ne_bot_iff _).2 ⟨_, qK_mem T act S hv, fun e => h0 (qK_inj T act S hs hv e)⟩
end UpperTheory.GalC.Alg
