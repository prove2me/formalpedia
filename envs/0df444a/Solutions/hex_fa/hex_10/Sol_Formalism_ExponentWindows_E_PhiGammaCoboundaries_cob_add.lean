-- Prove2me | solution 1 for Formalism.ExponentWindows.E.PhiGammaCoboundaries.cob_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:06:19.011262+00:00
-- url     : https://prove2.me/submissions/e7b47baa-e449-42b0-bef2-67993d8bd2b6

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_01.hex_a8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.PhiGammaCoboundaries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.ExponentWindows.E.PhiGammaCoboundaries
theorem _root_.solution (L : Lat B n V) {y z y' z' : ZMod n → V} (h : L.IsCobound y z)
    (h' : L.IsCobound y' z') : L.IsCobound (y + y') (z + z') := by
  obtain ⟨m, rfl, rfl⟩ := h
  obtain ⟨m', rfl, rfl⟩ := h'
  refine ⟨m + m', ?_, ?_⟩ <;> funext i <;> simp only [Lat.dφ, Lat.dγ, Pi.add_apply, map_add] <;> abel
end Formalism.ExponentWindows.E.PhiGammaCoboundaries
