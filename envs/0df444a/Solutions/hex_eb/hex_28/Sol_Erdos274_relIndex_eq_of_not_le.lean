-- Prove2me | solution 1 for Erdos274.relIndex_eq_of_not_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:48.982684+00:00
-- url     : https://prove2.me/submissions/36cfde0a-e8a4-4a9a-ba4a-b18749b35677

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_bc.hex_f5.Thm_Erdos274_relIndex_eq_one_or_of_prime

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]
namespace Erdos274
theorem _root_.solution (hq : (L.relIndex H).Prime) {A : Subgroup G} (hAH : A ≤ H)
    (h : ¬ A ≤ L) : L.relIndex A = L.relIndex H :=
  (relIndex_eq_one_or_of_prime hAH hN hq).resolve_left
    fun h1 ↦ h (Subgroup.relIndex_eq_one.mp h1)
end Erdos274
