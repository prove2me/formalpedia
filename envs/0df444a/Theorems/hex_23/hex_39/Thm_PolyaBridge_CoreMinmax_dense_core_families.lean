-- Prove2me | Theorems.hex_23.hex_39.Thm_PolyaBridge_CoreMinmax_dense_core_families
-- name    : PolyaBridge.CoreMinmax.dense_core_families
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:08:35.641516+00:00
-- url     : https://prove2.me/theorems/23394ce0-88b1-5504-9f3d-67e10c7734a2
-- title:
--   Core Minmax: dense core families
-- statement:
--   Density holds simultaneously for every entry of a finite family.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5242-L5244
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5242-L5244

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CoreMinmax.dense_core_families (S : Submodule ℝ V) (hS : Dense (S : Set V)) (n : ℕ) :
    Dense (Set.pi (Set.univ : Set (Fin n)) (fun _ => (S : Set V))) := by sorry
