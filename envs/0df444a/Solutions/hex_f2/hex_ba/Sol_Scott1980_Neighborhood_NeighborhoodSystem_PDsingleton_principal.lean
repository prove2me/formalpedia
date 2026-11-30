-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.PDsingleton_principal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:58:01.880592+00:00
-- url     : https://prove2.me/submissions/78a2a004-a5ac-4aec-85ae-b4074d25a782

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
import Theorems.hex_ab.hex_72.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDext
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_1f.hex_fe.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_singleton
import Theorems.hex_7d.hex_a8.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_upSet
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.PDmem_singleton
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution {X : Set α} (hX : V.mem X) :
    V.PDsingleton (V.principal hX) =
      V.PowerDomain.principal (V.PDmem_upSet hX) := by
  apply PDext
  intro W
  rw [PDmem_singleton, mem_principal, PowerDomain_mem]
  constructor
  · rintro ⟨Y, ⟨hYmem, hXY⟩, hPD, hsub⟩
    exact ⟨hPD, ((V.upSet_subset_iff hX).mpr hXY).trans hsub⟩
  · rintro ⟨hPD, hsub⟩
    exact ⟨X, ⟨hX, subset_rfl⟩, hPD, hsub⟩
end Scott1980.Neighborhood.NeighborhoodSystem
