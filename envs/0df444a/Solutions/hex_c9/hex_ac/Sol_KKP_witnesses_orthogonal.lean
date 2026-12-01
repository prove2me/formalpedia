-- Prove2me | solution 1 for KKP.witnesses_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:54.62776+00:00
-- url     : https://prove2.me/submissions/562fe6a7-8fff-4f50-a727-e1aeea9def40

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Theorems.hex_18.hex_de.Thm_KKP_balanced_part_sum

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    witnessU s ⬝ᵥ witnessV s = 0 := by
  simp [dotProduct, Fintype.sum_sum_type, witnessU, witnessV,
    Fintype.sum_prod_type, balanced_part_sum s hs]
end KKP
