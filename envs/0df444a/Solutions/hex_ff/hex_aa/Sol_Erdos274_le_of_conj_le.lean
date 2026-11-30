-- Prove2me | solution 1 for Erdos274.le_of_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:19.402786+00:00
-- url     : https://prove2.me/submissions/ebb9b5a2-605d-40b8-8ff6-78ce5dcf0359

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
namespace Erdos274
theorem _root_.solution {H L A : Subgroup G} (hLH : L ≤ H)
    (hN : (L.subgroupOf H).Normal) {y : G} (hy : y ∈ H)
    (h : ∀ s ∈ A, y * s * y⁻¹ ∈ L) : A ≤ L := by
  intro s hs
  have hys := h s hs
  have hmem : (⟨y * s * y⁻¹, hLH hys⟩ : H) ∈ L.subgroupOf H := hys
  have := hN.conj_mem _ hmem ⟨y⁻¹, H.inv_mem hy⟩
  simpa [Subgroup.mem_subgroupOf, mul_assoc] using this
end Erdos274
