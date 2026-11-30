-- Prove2me | solution 1 for Erdos274.SevenCB.false_of_structure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:32:07.841843+00:00
-- url     : https://prove2.me/submissions/60000647-d931-45b3-9a5a-97fe173c35df

module
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
public import Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
public import Theorems.hex_1a.hex_1b.Thm_Erdos274_SevenCB_cb_loc
public import Theorems.hex_d0.hex_9b.Thm_Erdos274_Chamber_false_of_covering_chamber
public import Theorems.hex_c8.hex_25.Thm_Erdos274_ExactEight_exact_eight


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenCB
open QuotientShadow SevenJoin Chamber CyclotomicBlock ExactEight
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]
namespace Erdos274.SevenCB
theorem _root_.solution [Finite G] [Group.IsSolvable G] [F.Normal]
    (hres : IsPResidual 7 F) (hG : ∀ p, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F))
    (hne : (nonUniv C F).Nonempty) : False := by
  classical
  have := Fintype.ofFinite G
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine false_of_covering_chamber C F hG hdist hne (fun j hj ↦ ?_)
    fun j k hj δ hδj hδk _ ↦ exact_eight C F hres hj hδj hδk
  by_cases h7 : 7 ∣ loc C F j
  · exact Or.inl h7
  obtain ⟨q, hq, hq7, hqG, hdvd⟩ := cb_loc C F hres (Finset.mem_filter.mp hj).2 h7
  have hle := hG q hq hqG
  interval_cases q
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact Or.inr (Or.inl hdvd)
  · exact Or.inr (Or.inr (Or.inl hdvd))
  · exact absurd hq (by norm_num)
  · exact Or.inr (Or.inr (Or.inr hdvd))
  · exact absurd hq (by norm_num)
  · exact absurd rfl hq7
end Erdos274.SevenCB
