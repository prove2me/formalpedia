-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.tuningMonomial_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:09:32.633753+00:00
-- url     : https://prove2.me/submissions/1ca9ae81-e5b9-4f6a-8547-fadf208b0e03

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
theorem solution (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    tuningMonomial k J m c = ∏ j ∈ Finset.range m, derivIdealIterate k j J ^ c j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
