-- Prove2me | solution 1 for Erdos274.ApexCharging.shift_mono_up
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:24.071502+00:00
-- url     : https://prove2.me/submissions/1efb3e1a-b20c-4357-81f0-8c3476e9cb76

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_a1.hex_ac.Thm_Erdos274_ApexCharging_mem_shift_up

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
namespace Erdos274.ApexCharging
theorem _root_.solution {H : Set (ι → ℕ)} {e e' : ι → ℕ} (h : e ≤ e') :
    shift e' (up H) ⊆ shift e (up H) := fun _ hz ↦ by
  obtain ⟨g, hg, hle⟩ := mem_shift_up.1 hz
  exact mem_shift_up.2 ⟨g, hg, (add_le_add le_rfl h).trans hle⟩
end Erdos274.ApexCharging
