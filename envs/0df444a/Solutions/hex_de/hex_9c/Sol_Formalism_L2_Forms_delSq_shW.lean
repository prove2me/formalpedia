-- Prove2me | solution 1 for Formalism.L2.Forms.delSq_shW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:38:04.62325+00:00
-- url     : https://prove2.me/submissions/8c1e23e9-3221-42b4-b0ab-7ead7151a516

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_5d.hex_e0.Def_Formalism_LocalToGlobal_HermitianForms_DetShiftShW
import Theorems.hex_de.hex_e0.Thm_Formalism_L2_Forms_natW_shW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions
variable {N : ℕ}
namespace Formalism.L2.Forms
theorem _root_.solution (R : Type) [CommRing R] (l : DomWeight N) (c : ℤ) : delSq R N (shW l c) = delSq R N l := by
  unfold delSq
  rw [natW_shW]
end Formalism.L2.Forms
