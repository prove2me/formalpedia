-- Prove2me | solution 1 for Erdos274.ExactEight.exact_eight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:22.024428+00:00
-- url     : https://prove2.me/submissions/710dcee2-e1dd-4afc-ac50-5ab999297ecd

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
public import Theorems.hex_c7.hex_74.Thm_Erdos274_ExactEight_dvd_of_meet_of_succ
public import Theorems.hex_46.hex_df.Thm_Erdos274_SevenInstance_orderOf_two


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExactEight
open MulAction QuotientShadow SevenJoin Chamber CyclotomicBlock
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.ExactEight
theorem _root_.solution (hres : IsPResidual 7 F) {j k : κ} {δ : G ⧸ F}
    (hj : loc C F j = 2 ^ orderOf (2 : ZMod 7))
    (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) :
    7 ∣ loc C F k ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F k := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h8 : 2 ^ orderOf (2 : ZMod 7) = 7 + 1 := by norm_num [SevenInstance.orderOf_two]
  rw [h8] at hj ⊢
  exact dvd_of_meet_of_succ C F hres hj hδj hδk
end Erdos274.ExactEight
