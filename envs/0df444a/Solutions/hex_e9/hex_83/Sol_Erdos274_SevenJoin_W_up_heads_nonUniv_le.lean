-- Prove2me | solution 1 for Erdos274.SevenJoin.W_up_heads_nonUniv_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:52.457446+00:00
-- url     : https://prove2.me/submissions/0c4db7a7-0f09-41e2-be65-2dedc22af4da

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Theorems.hex_2f.hex_13.Thm_Erdos274_SevenJoin_ncard_div_le
public import Theorems.hex_89.hex_cc.Thm_Erdos274_SevenJoin_W_up_heads_family_le
public import Theorems.hex_ac.hex_db.Thm_Erdos274_SevenJoin_card_mul_ncard_le_of_meet
public import Theorems.hex_67.hex_fb.Thm_Erdos274_SevenJoin_not_le_of_meet


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi
namespace Erdos274.SevenJoin
theorem _root_.solution [Fintype ι] [Group.IsSolvable G]
    (hsm : Smooth q (Nat.card G)) :
    W (ratio q) (up ((((nonUniv C F).image (head C F)).image (vec q) : Finset (ι → ℕ)) :
      Set (ι → ℕ))) ≤
        (PiN q : ℝ≥0∞) * ((∑ j ∈ nonUniv C F, ((C.parts j).index : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  classical
  refine (W_up_heads_family_le C F hq hqi hsm _).trans ?_
  gcongr
  refine ncard_div_le C F _ _ (card_mul_ncard_le_of_meet C F _ _ fun k δ hδ hδk ↦ ?_)
  obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.mp hδ
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, not_le_of_meet C F (Finset.mem_filter.mp hj).2 hδj hδk⟩
end Erdos274.SevenJoin
