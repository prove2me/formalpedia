-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.tunedIdeal_eq_iSup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:48:20.433952+00:00
-- url     : https://prove2.me/submissions/ef4b716c-9a56-4e1d-b0a1-52d9edcc056b

import Mathlib
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_c0.hex_2d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
theorem solution (J : Ideal S) (m s : ℕ) :
    tunedIdeal k J m s = ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ tuningWeight m c, tuningMonomial k J m c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
