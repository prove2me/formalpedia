-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.lc_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:23.500166+00:00
-- url     : https://prove2.me/submissions/1971c276-b895-43e1-8108-969755402265

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O]
variable {V V' : Type} [AddCommGroup V] [Module (PowerSeries O) V] [AddCommGroup V']
  [Module (PowerSeries O) V']
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (B : Base O) (K : ℕ) (D : AddSubgroup V) {d : V} (hd : d ∈ D) :
    B.lc ^ K • d ∈ D := by
  have : B.lc ^ K = ((B.ℓ ^ K : ℕ) : PowerSeries O) := by simp [Base.lc]
  rw [this, Nat.cast_smul_eq_nsmul]
  exact D.nsmul_mem hd _
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
