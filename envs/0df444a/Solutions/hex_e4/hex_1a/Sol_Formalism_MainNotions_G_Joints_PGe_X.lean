-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PGe_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:02.300058+00:00
-- url     : https://prove2.me/submissions/71cd977a-6910-4157-90fa-24165f885054

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_8c.hex_8a.Thm_Formalism_MainNotions_G_Joints_LGe_zero
import Theorems.hex_87.hex_3e.Thm_Formalism_MainNotions_G_Joints_LGe_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {B : Type*} [CommRing B]
variable {σ : Type*}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (v : σ) : PGe 0 (X v : MvPolynomial σ (LaurentPolynomial B)) := by
  intro m; rw [MvPolynomial.coeff_X]; split_ifs
  · exact LGe_one
  · exact LGe_zero 0
end Formalism.MainNotions.G.Joints
