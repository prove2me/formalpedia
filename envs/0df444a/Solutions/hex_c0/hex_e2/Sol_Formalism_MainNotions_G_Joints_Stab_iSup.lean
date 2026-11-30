-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Stab_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:04.780445+00:00
-- url     : https://prove2.me/submissions/0f691c3c-92b5-4699-b6ad-d2d1e6f11a76

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {J : Sort*} (f : J → Submodule K V) (h : ∀ i, Stab E (f i)) : Stab E (⨆ i, f i) := by
  intro a b x hx
  have hle : (⨆ i, f i) ≤ (⨆ i, f i).comap (E a b) :=
    iSup_le fun i y hy => Submodule.mem_iSup_of_mem i (h i a b y hy)
  exact hle hx
end Formalism.MainNotions.G.Joints
