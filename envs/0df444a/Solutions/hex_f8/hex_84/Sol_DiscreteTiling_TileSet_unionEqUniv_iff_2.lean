-- Prove2me | solution 2 for DiscreteTiling.TileSet.unionEqUniv_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:05:43.602627+00:00
-- url     : https://prove2.me/submissions/281d03bf-7f5a-462b-92d2-ddddfc3e19d9

module
public import Definitions.hex_67.hex_fd.Def_AM_Mathlib_Combinatorics_Tiling_Function_Basic
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Definitions.hex_92.hex_b8.Def_AM_Mathlib_Combinatorics_Tiling_Function_Union
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ ιₜ' : Type*}
open DiscreteTiling.TileSet
theorem solution {t : TileSet ps ιₜ} : t.UnionEqUniv ↔ (⋃ i, (t i : Set X)) = Set.univ := by 
  exact Iff.rfl
