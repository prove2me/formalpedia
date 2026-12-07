-- Prove2me | solution 2 for Front.shrink_eq_shrinkOn_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:35:01.732331+00:00
-- url     : https://prove2.me/submissions/1af15bca-2aef-49f3-ba57-3e1f9d0c80a1

module
public import Definitions.hex_c9.hex_40.Def_LeanPool_NashWilliams_Combinatorics_Front_Rank
public import Definitions.hex_e9.hex_fc.Def_LeanPool_NashWilliams_Combinatorics_Front_Shrink
set_option autoImplicit true
@[expose] public section
public section
open Set List
noncomputable section
open Front
variable {F : Set (List ℕ)} {M : ℕ → ℕ}
theorem solution (F : Set (List ℕ)) (N : ℕ → ℕ) :
    shrink F N = shrinkOn F (Set.range N) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
