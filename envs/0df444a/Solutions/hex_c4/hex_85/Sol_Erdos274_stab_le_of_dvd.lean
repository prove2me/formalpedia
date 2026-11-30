-- Prove2me | solution 1 for Erdos274.stab_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:57.091453+00:00
-- url     : https://prove2.me/submissions/9116a076-3e4d-435e-9d9a-46ab4b3a36dc

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Theorems.hex_eb.hex_28.Thm_Erdos274_relIndex_eq_of_not_le

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
variable {H L : Subgroup G} [hN : (L.subgroupOf H).Normal]
namespace Erdos274
theorem _root_.solution (hq : (L.relIndex H).Prime) (x : Ω) {n : ℕ}
    (hcop : Nat.Coprime n (Nat.card (H ⊓ stabilizer G x : Subgroup G)))
    (hdvd : L.relIndex H ∣ n) : H ⊓ stabilizer G x ≤ L := by
  by_contra h
  have h1 := relIndex_eq_of_not_le hq (inf_le_left : H ⊓ stabilizer G x ≤ H) h
  have h2 : L.relIndex H ∣ Nat.card (H ⊓ stabilizer G x : Subgroup G) :=
    h1 ▸ Subgroup.relIndex_dvd_card (H := L) (K := H ⊓ stabilizer G x)
  exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hdvd h2)
end Erdos274
