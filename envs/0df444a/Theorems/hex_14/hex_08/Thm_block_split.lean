-- Prove2me | Theorems.hex_14.hex_08.Thm_block_split
-- name    : block_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:05.941002+00:00
-- url     : https://prove2.me/theorems/1408190e-9fae-51e7-8de0-0c497ba4b203
-- title:
--   block split: block split
-- statement:
--   Splitting a vector into a block part and the rest.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4277-L4297
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4277-L4297

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]

theorem block_split {ι : Type*} [Fintype ι] [DecidableEq ι] (u : OrthonormalBasis ι ℂ F)
    (Z : Finset ι) (x : F) :
    let z := ∑ i ∈ Z, ⟪u i, x⟫_ℂ • u i
    (∀ j, ⟪u j, x - z⟫_ℂ = if j ∈ Z then 0 else ⟪u j, x⟫_ℂ) ∧
      ‖x‖ ^ 2 = ‖x - z‖ ^ 2 + ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 = ∑ i ∈ Z, ‖⟪u i, x⟫_ℂ‖ ^ 2 := by sorry
