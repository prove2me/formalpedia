-- Prove2me | solution 1 for SheetDecomposition.CovAlg.mon_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:06:44.847605+00:00
-- url     : https://prove2.me/submissions/ad664210-df2b-4785-82bc-a9677f24806d

import Mathlib
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovAlg
open Polynomial
namespace SheetDecomposition.CovAlg
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (a : Fin d → R) (f : R →+* S) :
    (mon a).map f = mon fun j => f (a j) := by
  simp [mon, Polynomial.map_sum]
end SheetDecomposition.CovAlg
