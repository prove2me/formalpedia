-- Prove2me | Theorems.hex_33.hex_2f.Thm_SoficGroups_boundary_agreementSet_le_commutationDefect
-- name    : SoficGroups.boundary_agreementSet_le_commutationDefect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:18.478977+00:00
-- url     : https://prove2.me/theorems/332fcb34-9758-41a0-9e2b-b2880163fcb9
-- title:
--   SoficGroups.boundary_agreementSet_le_commutationDefect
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

theorem SoficGroups.boundary_agreementSet_le_commutationDefect {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (c c' : Equiv.Perm V) :
    boundary σ (agreementSet c c') ≤
      permutationCommutationDefect σ c +
        permutationCommutationDefect σ c' := by sorry
