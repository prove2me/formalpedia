-- Prove2me | Theorems.hex_16.hex_2c.Thm_SoficGroups_exists_maximal_componentRankMass
-- name    : SoficGroups.exists_maximal_componentRankMass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:19.999052+00:00
-- url     : https://prove2.me/theorems/162c1702-ebff-4eb2-b1e5-5eaeb2f827a8
-- title:
--   SoficGroups.exists_maximal_componentRankMass
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
universe u v w
open scoped Pointwise commutatorElement symmDiff

theorem SoficGroups.exists_maximal_componentRankMass
    {V : Type*}
    (C : Finset V) (b : V → ℤ) (hC : C.Nonempty) :
    ∃ j ∈ C.image b,
      ∀ k ∈ C.image b,
        componentRankMass C b k ≤ componentRankMass C b j := by sorry
