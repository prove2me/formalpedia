-- Prove2me | solution 1 for Subgroup.PrimeNormalChain.comap_subtype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:10.919511+00:00
-- url     : https://prove2.me/submissions/569696f9-f644-411e-a1c3-5c522db52816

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
theorem _root_.solution {G : Type u} [Group G] {H : Subgroup G}
    (c : PrimeNormalChain H) : PrimeNormalChain (⊤ : Subgroup H) := by
  induction c with
  | bot =>
      have hbot : (⊤ : Subgroup (⊥ : Subgroup G)) = ⊥ := by
        ext x
        obtain ⟨x, hx⟩ := x
        simp [Subgroup.mem_bot, Subtype.ext_iff, Subgroup.mem_bot.mp hx]
      rw [hbot]
      exact PrimeNormalChain.bot
  | @step H K hKH hnormal hprime tail ih =>
      have hmap := ih.map (Subgroup.inclusion hKH)
        (Subgroup.inclusion_injective hKH)
      have htop : (⊤ : Subgroup K).map (Subgroup.inclusion hKH) =
          K.subgroupOf H := by
        ext x
        constructor
        · rintro ⟨y, -, rfl⟩
          exact y.property
        · intro hx
          exact ⟨⟨(x : G), hx⟩, Subgroup.mem_top _, rfl⟩
      rw [htop] at hmap
      refine PrimeNormalChain.step le_top ?_ ?_ hmap
      · exact hnormal.comap (⊤ : Subgroup H).subtype
      · rw [Subgroup.relIndex_top_right]
        exact hprime
end Subgroup.PrimeNormalChain
