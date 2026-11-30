-- Prove2me | solution 1 for Formalism.ExponentWindows.dvd_of_dvd_mul_coprimeRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:49:57.200978+00:00
-- url     : https://prove2.me/submissions/2807ab08-3791-4a36-b068-341fcf57a409

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (P Q x : PowerSeries O) (hs : IsSat ϖ P)
    (hc : CoprimeRat ϖ P Q) (N : ℕ) (h : P ∣ Q * (C (ϖ ^ N) * x)) : P ∣ x := by
  obtain ⟨M, a, a', hM⟩ := hc
  apply hs (M + N) x
  have e : C (ϖ ^ (M + N)) * x = P * (a * (C (ϖ ^ N) * x)) + a' * (Q * (C (ϖ ^ N) * x)) := by
    rw [pow_add, map_mul, ← hM]
    ring
  rw [e]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)
end Formalism.ExponentWindows
