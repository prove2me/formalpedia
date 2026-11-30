-- Prove2me | solution 1 for Erdos274.ApexCharging.add_mem_shift_up
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:48:14.44315+00:00
-- url     : https://prove2.me/submissions/9f64320a-200b-4abc-a5d1-29080dfad9db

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
theorem _root_.solution {H : Set (ι → ℕ)} {hd l e : ι → ℕ} (hhd : hd ∈ up H)
    (hle : e ≤ l) : hd + l ∈ shift e (up H) := by
  obtain ⟨g, hg, hgd⟩ := hhd
  exact mem_shift_up.2 ⟨g, hg, add_le_add hgd hle⟩
end Erdos274.ApexCharging
