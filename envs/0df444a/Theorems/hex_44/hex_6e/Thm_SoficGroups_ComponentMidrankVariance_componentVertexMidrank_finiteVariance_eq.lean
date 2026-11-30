-- Prove2me | Theorems.hex_44.hex_6e.Thm_SoficGroups_ComponentMidrankVariance_componentVertexMidrank_finiteVariance_eq
-- name    : SoficGroups.ComponentMidrankVariance.componentVertexMidrank_finiteVariance_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:21.023082+00:00
-- url     : https://prove2.me/theorems/446e945d-8d41-44d2-8382-1dac6f386d92
-- title:
--   SoficGroups.ComponentMidrankVariance.componentVertexMidrank_finiteVariance_eq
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
open SoficGroups.ComponentMidrankVariance
open scoped BigOperators

theorem SoficGroups.ComponentMidrankVariance.componentVertexMidrank_finiteVariance_eq
    {V : Type*}
    (C : Finset V) (b : V → ℤ) (hC : C.Nonempty) :
    SoficGroups.CheegerPoincare.finiteVariance
      (fun x : {x // x ∈ C} =>
        SoficGroups.componentVertexMidrank C b x) =
      SoficGroups.midrankVariance (SoficGroups.componentRankMassList C b) := by sorry
