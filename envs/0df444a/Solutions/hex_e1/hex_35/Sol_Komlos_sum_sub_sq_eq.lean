-- Prove2me | solution 1 for Komlos.sum_sub_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:22:45.474678+00:00
-- url     : https://prove2.me/submissions/6cffaf27-dcc1-4ce7-91e5-e789f6c3753a

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tr_zero



set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution {ι : Type*} {s : Finset ι} {p q : ι → ℝ} (hp : ∑ i ∈ s, p i ^ 2 = 1)
    (hq : ∑ i ∈ s, q i ^ 2 = 1) : ∑ i ∈ s, (p i - q i) ^ 2 = 2 - 2 * ∑ i ∈ s, p i * q i := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, hp, hq, mul_assoc, ← mul_sum]
  ring
end Komlos
