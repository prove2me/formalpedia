-- Prove2me | solution 1 for Erdos274.card_stabilizer_quotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:50.687607+00:00
-- url     : https://prove2.me/submissions/4cc44eba-67fe-4377-b066-f3d8a37cf650

module
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
universe u v w
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
namespace Erdos274
theorem _root_.solution [Finite G] (X : Subgroup G) (x : G ⧸ X) :
    Nat.card (stabilizer G x) = Nat.card X := by
  have h1 : (stabilizer G x).index = X.index := index_stabilizer_of_transitive G x
  have h2 := (stabilizer G x).card_mul_index
  have h3 := X.card_mul_index
  rw [h1, ← h3] at h2
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero X.index_ne_zero_of_finite) h2
end Erdos274
