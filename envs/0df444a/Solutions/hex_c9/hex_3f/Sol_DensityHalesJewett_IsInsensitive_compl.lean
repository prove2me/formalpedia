-- Prove2me | solution 1 for DensityHalesJewett.IsInsensitive.compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:30.757141+00:00
-- url     : https://prove2.me/submissions/86694c93-5f26-4891-9237-6b18bd9cb19e

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.IsInsensitive
namespace DensityHalesJewett.IsInsensitive
theorem _root_.solution {α ι : Type*} [Fintype (ι → α)] [DecidableEq (ι → α)]
    {i j : α} {D : Finset (ι → α)} (hD : IsInsensitive i j D) :
    IsInsensitive i j Dᶜ := by
  intro x y hxy
  simp only [mem_compl, hD hxy]
end DensityHalesJewett.IsInsensitive
