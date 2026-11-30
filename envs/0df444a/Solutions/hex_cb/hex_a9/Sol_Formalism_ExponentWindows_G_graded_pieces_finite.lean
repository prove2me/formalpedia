-- Prove2me | solution 1 for Formalism.ExponentWindows.G.graded_pieces_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:35:21.729731+00:00
-- url     : https://prove2.me/submissions/465d9e54-72b4-4385-8b3b-6e1b27ca9e38

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : KillingPolynomialFinite := by
  rintro LL D _ _ _ X X' ⟨hm, ⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ ⟨hm', ⟨lo', hlo'⟩, ⟨hi', hhi'⟩⟩
  apply (Set.finite_Icc (min lo lo') (max hi hi')).subset
  intro i hne
  simp only [Set.mem_setOf_eq] at hne
  simp only [Set.mem_Icc]
  by_contra hc
  apply hne
  rcases not_and_or.mp hc with h | h
  · have h1 : X i = ⊥ := le_bot_iff.mp (by rw [← hlo]; exact hm (by omega))
    have h2 : X' i = ⊥ := le_bot_iff.mp (by rw [← hlo']; exact hm' (by omega))
    rw [h1, h2]
  · have h1 : X i = ⊤ := top_le_iff.mp (by rw [← hhi]; exact hm (by omega))
    have h2 : X' i = ⊤ := top_le_iff.mp (by rw [← hhi']; exact hm' (by omega))
    rw [h1, h2]
end Formalism.ExponentWindows.G
