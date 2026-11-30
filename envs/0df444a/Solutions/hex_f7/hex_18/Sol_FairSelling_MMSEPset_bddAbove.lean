-- Prove2me | solution 1 for FairSelling.MMSEPset_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:33:35.120487+00:00
-- url     : https://prove2.me/submissions/698e843d-e777-4db8-997f-68e0faa05f51

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_c1.hex_85.Def_RequestProject_EqualProceeds
import Theorems.hex_83.hex_42.Thm_FairSelling_MMSEPset_subset_MMSset
import Theorems.hex_3d.hex_cc.Thm_FairSelling_MMSset_bddAbove

set_option autoImplicit true
open scoped BigOperators
open FairSelling
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
namespace FairSelling
theorem _root_.solution (v p : G → ℝ) (hn : 0 < n) (hv : ∀ g, 0 ≤ v g) (hp : ∀ g, 0 ≤ p g) :
    BddAbove (MMSEPset n v p) :=
  (MMSset_bddAbove v p hn hv hp).mono (MMSEPset_subset_MMSset v p)
end FairSelling
