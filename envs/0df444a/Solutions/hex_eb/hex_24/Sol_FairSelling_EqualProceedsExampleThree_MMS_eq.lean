-- Prove2me | solution 1 for FairSelling.EqualProceedsExampleThree.MMS_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:33:46.940702+00:00
-- url     : https://prove2.me/submissions/61a836ee-4fd9-43fa-bb9a-c4f2edd7ca79

import Mathlib
import Definitions.hex_c1.hex_85.Def_RequestProject_EqualProceeds
import Definitions.hex_35.hex_58.Def_RequestProject_EqualProceedsExamples
import Theorems.hex_74.hex_ab.Thm_FairSelling_EqualProceedsExampleThree_val_nonneg
import Theorems.hex_1b.hex_c4.Thm_FairSelling_EqualProceedsExampleThree_price_nonneg
import Theorems.hex_c3.hex_0e.Thm_FairSelling_EqualProceedsExampleThree_PS_eq
import Theorems.hex_db.hex_94.Thm_FairSelling_EqualProceedsExampleThree_out1_valid
import Theorems.hex_b1.hex_f9.Thm_FairSelling_EqualProceedsExampleThree_util_out1
import Theorems.hex_3d.hex_cc.Thm_FairSelling_MMSset_bddAbove
import Theorems.hex_ea.hex_b6.Thm_FairSelling_MMSset_le_PS
import Theorems.hex_85.hex_6b.Thm_FairSelling_MMSset_nonempty


set_option autoImplicit true
open scoped BigOperators
open FairSelling
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.EqualProceedsExampleThree
variable (N : ℕ)
namespace FairSelling.EqualProceedsExampleThree
theorem _root_.solution : MMS (N + 1) (val N) (price N) = 1 := by
  apply le_antisymm
  · refine csSup_le (MMSset_nonempty _ _) fun r hr => ?_
    have := MMSset_le_PS (val N) (price N) (Nat.succ_pos N) (val_nonneg N) (price_nonneg N) hr
    rwa [PS_eq] at this
  · refine le_csSup (MMSset_bddAbove _ _ (Nat.succ_pos N) (val_nonneg N) (price_nonneg N)) ?_
    exact ⟨out1 N, out1_valid N, fun j => (util_out1 N j).ge⟩
end FairSelling.EqualProceedsExampleThree
