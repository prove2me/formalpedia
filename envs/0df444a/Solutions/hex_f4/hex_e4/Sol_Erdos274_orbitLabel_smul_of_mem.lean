-- Prove2me | solution 1 for Erdos274.orbitLabel_smul_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:19.258799+00:00
-- url     : https://prove2.me/submissions/d6e84faf-2593-411d-a6ae-049726595039

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_23.hex_5b.Thm_Erdos274_orbitBase_smul
public import Theorems.hex_df.hex_70.Thm_Erdos274_orbitLabel_smul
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
variable (H : Subgroup G)
variable (L : Subgroup G) [hN : (L.subgroupOf H).Normal]
variable {H L}
namespace Erdos274
theorem _root_.solution (ω : Ω) (x : H) (hx : (x : G) ∈ L) :
    orbitLabel H L (x • ω) = orbitLabel H L ω := by
  by_cases hc : H ⊓ stabilizer G (orbitBase H ω) ≤ L
  · rw [orbitLabel_smul hc, (QuotientGroup.eq_one_iff x).mpr hx, one_mul]
  · have hc' : ¬ H ⊓ stabilizer G (orbitBase H (x • ω)) ≤ L := by
      rwa [orbitBase_smul]
    simp only [orbitLabel, hc, hc', ↓reduceIte]
end Erdos274
