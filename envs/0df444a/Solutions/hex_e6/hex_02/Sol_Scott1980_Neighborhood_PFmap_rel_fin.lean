-- Prove2me | solution 1 for Scott1980.Neighborhood.PFmap_rel_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:14.33562+00:00
-- url     : https://prove2.me/submissions/231cbb95-2a2e-4164-98a1-9a8c70f5dc64

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Theorems.hex_89.hex_2e.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_PDunion


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution (f : ApproximableMap V W) {L₁ : List (Set α)} {L₂ : List (Set β)}
    (hL₁ : ∀ X ∈ L₁, V.mem X) (hL₂ : ∀ Y ∈ L₂, W.mem Y) :
    (PFmap f).rel (⋃ X ∈ L₁, V.upSet X) (⋃ Y ∈ L₂, W.upSet Y)
      ↔ ∀ X ∈ L₁, ∃ Y ∈ L₂, f.rel X Y := by
  constructor
  · rintro ⟨-, -, hbody⟩ X hX
    have hXin : X ∈ ⋃ X' ∈ L₁, V.upSet X' :=
      (V.mem_PDunion).mpr ⟨X, hX, hL₁ X hX, subset_rfl⟩
    obtain ⟨Z, hZin, hrel⟩ := hbody X hXin
    obtain ⟨Y, hY, hZmem, hZsub⟩ := (W.mem_PDunion).mp hZin
    exact ⟨Y, hY, f.mono hrel subset_rfl hZsub (hL₁ X hX) (hL₂ Y hY)⟩
  · intro hgen
    refine ⟨⟨L₁, hL₁, rfl⟩, ⟨L₂, hL₂, rfl⟩, ?_⟩
    rintro Z hZin
    obtain ⟨X, hX, hZmem, hZsub⟩ := (V.mem_PDunion).mp hZin
    obtain ⟨Y, hY, hrel⟩ := hgen X hX
    exact ⟨Y, (W.mem_PDunion).mpr ⟨Y, hY, hL₂ Y hY, subset_rfl⟩,
      f.mono hrel hZsub subset_rfl hZmem (hL₂ Y hY)⟩
end Scott1980.Neighborhood
