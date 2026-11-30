-- Prove2me | Theorems.hex_34.hex_66.Thm_RamanujanNested_rollUpNS_altCoeffR_bounded
-- name    : RamanujanNested.rollUpNS_altCoeffR_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:54:58.444977+00:00
-- url     : https://prove2.me/theorems/34665dde-9433-5efc-b1ea-e3f923126b58
-- title:
--   Ramanujan Nested: roll Up NS alt Coeff R bounded
-- statement:
--   **Moving-ceiling boundedness, signed family.** Unlike `NthRootChain.lean`,
--   the invariant tracked is `1 ≤ · ≤ N`, not `0 ≤ · ≤ N`: seed `T = 0` genuinely
--   breaks for odd `n` (the radicand can go negative), but seed `T ≥ 1` never
--   does, by `altSum_shift_ge_one`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L190-L239
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L190-L239

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset

theorem RamanujanNested.rollUpNS_altCoeffR_bounded {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (N T : ℝ), 2 ≤ N → 1 ≤ T → T ≤ N →
      1 ≤ rollUpNS n (altCoeffR n N) T d ∧ rollUpNS n (altCoeffR n N) T d ≤ N := by sorry
