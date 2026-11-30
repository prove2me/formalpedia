-- Prove2me | solution 1 for P2M_Formalism_L2_Forms_half_gap__f32c3b9c300b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:04:10.007666+00:00
-- url     : https://prove2.me/submissions/4fed7e95-c90b-4006-86fd-0eb7162f3972

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace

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
namespace Formalism.L2.Forms
theorem _root_.solution (a b : ℚ) (ha : ∃ z : ℤ, a = z + 1 / 2) (hb : ∃ z : ℤ, b = z) (hab : a < b) : a + 1 / 2 ≤ b := by
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨z', rfl⟩ := hb
  have : z + 1 ≤ z' := by
    by_contra hc
    have h1 : z' ≤ z := by omega
    have h2 : (z' : ℚ) ≤ z := by exact_mod_cast h1
    linarith
  have h2 : ((z : ℚ) + 1) ≤ z' := by exact_mod_cast this
  linarith
end Formalism.L2.Forms
