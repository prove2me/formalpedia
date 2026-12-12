-- Prove2me | solution 1 for TreeCoverHarmonicSharp.bGrid_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:08:32.257995+00:00
-- url     : https://prove2.me/submissions/1f40c9eb-6b57-4306-b3c3-21904826a452

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Theorems.hex_cf.hex_db.Thm_TreeCoverHarmonicSharp_bGridAux_spec
import Theorems.hex_e3.hex_9e.Thm_TreeCoverHarmonicSharp_bgrid_sharp_sq_bound

open TreeCoverHarmonicSharp

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (bGrid m - 1) * (bGrid m - 1) + 3 ≤ 4 * m ∧
    (bGrid m / 2) * ((bGrid m + 1) / 2) ≥ m := by
  have hspec := bGridAux_spec m (2 * m + 2) 0 hm (by omega) (fun t ht => by omega)
  exact ⟨bgrid_sharp_sq_bound m (bGrid m) hspec.1 hspec.2.1, hspec.2.2⟩
