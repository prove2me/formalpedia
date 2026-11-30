-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoDecomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:54:05.771149+00:00
-- url     : https://prove2.me/submissions/d041e60a-0132-4ec1-afcb-0b001ed364f7

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_49.hex_79.Thm_Formalism_MainNotions_G_Joints_decomp_of_indep_top
import Theorems.hex_d6.hex_84.Thm_Formalism_MainNotions_G_Joints_isoSub_top
import Theorems.hex_c0.hex_3b.Thm_Formalism_MainNotions_G_Joints_isoSub_indep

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
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (hE : IsGLRep E) :
    ∃ e : (Fin n → ℤ) → Module.End K V, DecSys (isoSub E) e :=
  decomp_of_indep_top (isoSub E) (isoSub_indep E D h2 hE) (isoSub_top E D h2 hE)
end Formalism.MainNotions.G.Joints
