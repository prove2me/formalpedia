-- Prove2me | solution 1 for Formalism.ExponentWindows.range_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:42.506881+00:00
-- url     : https://prove2.me/submissions/00037738-002e-4610-bce7-0acf736a3a22

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (x : ℕ → ℕ) (hmono : StrictMono x) (hx0 : x 0 = 0) (M : ℕ)
    (hM : ∀ m, x (m + M) = x m + n) (r q : ℕ) :
    (∃ m, x m = r + q * n) ↔ ∃ m, x m = r := by
  have hup : ∀ m q, x (m + q * M) = x m + q * n := by
    intro m q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show m + (q + 1) * M = (m + q * M) + M by ring, hM, ih]; ring
  constructor
  · induction q with
    | zero => simp
    | succ q ih =>
      rintro ⟨m, hm⟩
      apply ih
      by_cases hmM : m < M
      · exfalso
        have h1 := hmono hmM
        have h2 := hM 0
        rw [zero_add, hx0, zero_add] at h2
        rw [h2] at h1
        nlinarith
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + M := ⟨m - M, by omega⟩
        refine ⟨m', ?_⟩
        rw [hM] at hm
        nlinarith
  · rintro ⟨m, hm⟩
    exact ⟨m + q * M, by rw [hup, hm]⟩
end Formalism.ExponentWindows
