-- Prove2me | solution 1 for Komlos.sum_gridF_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:00:00.643809+00:00
-- url     : https://prove2.me/submissions/b665792c-ba61-44eb-afba-2487f2d4e4e8

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Theorems.hex_15.hex_c0.Thm_Komlos_finsum_gridF_sq

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution {N : ℕ} (hN : 0 < N) {K : Finset ℤ} (hK : Function.support (gridF N) ⊆ K) :
    ∑ j ∈ K, gridF N j ^ 2 = 1 := by
  rw [← finsum_eq_sum_of_support_subset _ ?_]
  · exact finsum_gridF_sq hN
  · rwa [Function.support_pow _ two_ne_zero]
end Komlos
