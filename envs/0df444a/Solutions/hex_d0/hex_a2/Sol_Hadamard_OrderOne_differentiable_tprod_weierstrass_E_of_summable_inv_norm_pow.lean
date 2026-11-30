-- Prove2me | solution 1 for Hadamard.OrderOne.differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:49:20.659745+00:00
-- url     : https://prove2.me/submissions/70e1ae35-c8b4-479c-9249-fec2fe7d460e

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Theorems.hex_2f.hex_52.Thm_Hadamard_OrderOne_differentiableOn_tprod_weierstrass_E_of_summable_inv_norm_pow

set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ (p + 1))) :
    Differentiable ℂ (fun w : ℂ => ∏' i : ι, weierstrass_E p (w / z i)) := by
  have hOn :
      DifferentiableOn ℂ (fun w : ℂ => ∏' i : ι, weierstrass_E p (w / z i)) (Set.univ : Set ℂ) :=
    differentiableOn_tprod_weierstrass_E_of_summable_inv_norm_pow (z := z) (p := p) hz0 h
  intro w
  exact
    (hOn w (Set.mem_univ w)).differentiableAt
      (IsOpen.mem_nhds isOpen_univ (Set.mem_univ w))
end Hadamard.OrderOne
