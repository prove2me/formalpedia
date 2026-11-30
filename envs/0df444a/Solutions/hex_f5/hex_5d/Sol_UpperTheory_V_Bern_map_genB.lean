-- Prove2me | solution 1 for UpperTheory.V.Bern.map_genB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:30:45.31742+00:00
-- url     : https://prove2.me/submissions/9a468f91-d8a4-48fe-96e2-690482fd5f68

import Mathlib
import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.Bern
namespace UpperTheory.V.Bern
theorem _root_.solution {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {N : ℕ} (f : R →+* S) (k : ℕ)
    (Φ : ZMod N → R) : f (genB k Φ) = genB k (fun a => f (Φ a)) := by
  unfold genB
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, RingHom.map_rat_algebraMap]
end UpperTheory.V.Bern
