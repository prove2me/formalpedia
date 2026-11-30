-- Prove2me | solution 1 for FairSelling.canonical_strict_trivial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:01:26.433098+00:00
-- url     : https://prove2.me/submissions/c4a85134-9c50-4b52-b46f-88cbb59927b6

import Mathlib
import Definitions.hex_3a.hex_57.Def_RequestProject_CanonicalPartition
import Definitions.hex_cc.hex_da.Def_RequestProject_MatchingPhase
import Definitions.hex_15.hex_4b.Def_RequestProject_CanonicalStrict
import Theorems.hex_f1.hex_aa.Thm_FairSelling_cashPrice_none
import Theorems.hex_ba.hex_ab.Thm_FairSelling_cashPrice_some
import Theorems.hex_66.hex_4f.Thm_FairSelling_cashVal_none
import Theorems.hex_cd.hex_7e.Thm_FairSelling_cashVal_some
import Theorems.hex_89.hex_ab.Thm_FairSelling_mem_optionGoods
import Theorems.hex_d5.hex_ea.Thm_FairSelling_restrictVal_mem
attribute [local simp] FairSelling.cashPrice_none
attribute [local simp] FairSelling.cashPrice_some
attribute [local simp] FairSelling.cashVal_none
attribute [local simp] FairSelling.cashVal_some
attribute [local simp] FairSelling.mem_optionGoods
attribute [local simp] FairSelling.restrictVal_mem



set_option autoImplicit true
open scoped BigOperators
set_option maxHeartbeats 1000000
open FairSelling
variable {G : Type*} [Fintype G] [DecidableEq G]
omit [Fintype G] [DecidableEq G]
namespace FairSelling
theorem _root_.solution (w p : G → ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    ∃ (kept : Fin 3 → Finset G) (sold : Finset G) (money : Fin 3 → ℝ) (leftover : Fin 3),
      IsCanonicalStrict w p τ kept sold money leftover :=
  ⟨fun _ => ∅, ∅, fun _ => 0, 0,
    ⟨fun _ _ _ => by simp, fun _ => by simp, fun _ => le_rfl, by simp,
      fun _ => by simpa [vbarSum] using hτ, fun _ _ => Or.inl rfl⟩,
    by simp, fun _ _ => Or.inl rfl⟩
end FairSelling
