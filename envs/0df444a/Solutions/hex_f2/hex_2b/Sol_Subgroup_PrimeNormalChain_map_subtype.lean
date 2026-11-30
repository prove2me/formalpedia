-- Prove2me | solution 1 for Subgroup.PrimeNormalChain.map_subtype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:26.625589+00:00
-- url     : https://prove2.me/submissions/ad6946d4-6f88-4122-b098-3fe8d335c21d

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Theorems.hex_0c.hex_75.Thm_Subgroup_PrimeNormalChain_map

set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v
open Subgroup.PrimeNormalChain
namespace Subgroup.PrimeNormalChain
theorem _root_.solution {G : Type u} [Group G] (H : Subgroup G)
    (c : PrimeNormalChain (⊤ : Subgroup H)) : PrimeNormalChain H := by
  have he : Subgroup.map H.subtype ⊤ = H := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
  rw [← he]
  exact c.map H.subtype H.subtype_injective
end Subgroup.PrimeNormalChain
