-- Prove2me | solution 1 for Subgroup.PrimeNormalChain.of_isSolvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:51.483699+00:00
-- url     : https://prove2.me/submissions/2f95dfa2-b9d7-4951-b808-14b870902b50

module
public import Definitions.hex_da.hex_a8.Def_Erdos274_FiniteGroup_MaximalNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
public import Theorems.hex_48.hex_b9.Thm_Erdos274_exists_maximal_normal
public import Theorems.hex_7a.hex_64.Thm_Erdos274_isSimpleGroup_quotient_of_maximal_normal
public import Theorems.hex_f2.hex_2b.Thm_Subgroup_PrimeNormalChain_map_subtype

section
@[expose] public section
namespace Subgroup
universe u
private theorem primeNormalChain_top_of_isSolvable_aux :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → Subgroup.PrimeNormalChain (⊤ : Subgroup G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ _ hn
    rcases subsingleton_or_nontrivial G with hs | hs
    · have htop : (⊤ : Subgroup G) = ⊥ := by
        ext x
        simp [Subsingleton.elim x 1]
      exact htop ▸ Subgroup.PrimeNormalChain.bot
    · obtain ⟨L, hLnormal, hLne, hLmax⟩ := Erdos274.exists_maximal_normal G
      have := hLnormal
      have hsimple : IsSimpleGroup (G ⧸ L) :=
        Erdos274.isSimpleGroup_quotient_of_maximal_normal hLne hLmax
      -- The simple quotient of a solvable group is commutative, hence of
      -- prime order.
      have hcomm : ∀ a b : G ⧸ L, a * b = b * a :=
        IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
      let : CommGroup (G ⧸ L) :=
        { (inferInstance : Group (G ⧸ L)) with mul_comm := hcomm }
      have hprime : L.index.Prime := by
        rw [Subgroup.index_eq_card]
        exact IsSimpleGroup.prime_card
      -- Recurse into `L`.
      have hLlt : Nat.card L < n := by
        have hmul := Subgroup.card_mul_index L
        have hpos : 0 < Nat.card L := Nat.card_pos
        have hlt : Nat.card L < Nat.card L * L.index := lt_mul_of_one_lt_right hpos hprime.one_lt
        omega
      have tail : Subgroup.PrimeNormalChain L :=
        (ih (Nat.card L) hLlt L rfl).map_subtype L
      exact Subgroup.PrimeNormalChain.step le_top (hLnormal.subgroupOf ⊤)
        (by rwa [Subgroup.relIndex_top_right]) tail
end Subgroup
end
end

set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u
namespace Subgroup
namespace PrimeNormalChain
theorem _root_.solution (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] : Subgroup.PrimeNormalChain (⊤ : Subgroup G) :=
  primeNormalChain_top_of_isSolvable_aux (Nat.card G) G rfl
end PrimeNormalChain
end Subgroup
