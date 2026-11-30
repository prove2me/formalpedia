-- Prove2me | Theorems.hex_29.hex_cf.Thm_UpperTheory_finite_zp_module_torsion_free_splitting
-- name    : UpperTheory.finite_zp_module_torsion_free_splitting
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:36.672023+00:00
-- url     : https://prove2.me/theorems/29cfcd7e-063d-4eec-abdf-c5a4b15bf390
-- title:
--   Upper Theory: finite zp module torsion free splitting
-- statement:
--   The Upper Theory construction uses the finite zp module torsion free splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FiniteZpModuleTorsionFreeSplitting.lean#L5-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FiniteZpModuleTorsionFreeSplitting.lean#L5-L101

import Mathlib
import Definitions.hex_85.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteZpModuleTorsionFreeSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Topology

theorem UpperTheory.finite_zp_module_torsion_free_splitting :
    ∀ (l : ℕ) [Fact l.Prime] (N : Type) [AddCommGroup N] [Module ℤ_[l] N] [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℤ_[l] N] [T2Space N] [Module.Finite ℤ_[l] N], Finite ↥(Submodule.torsion ℤ_[l] N) ∧ ∃ (p : N →ₗ[ℤ_[l]] (Fin (Module.finrank ℤ_[l] N) → ℤ_[l])) (t : N →ₗ[ℤ_[l]] ↥(Submodule.torsion ℤ_[l] N)), Continuous p ∧ IsOpen (LinearMap.ker t : Set N) ∧ (∀ y : ↥(Submodule.torsion ℤ_[l] N), p y = 0 ∧ t y = y) ∧ Function.Bijective (fun y => (p y, t y)) := by sorry
