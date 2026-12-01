-- Prove2me | Theorems.hex_1a.hex_66.Thm_ThreeFlow_family_card_le
-- name    : ThreeFlow.family_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:37:39.109821+00:00
-- url     : https://prove2.me/theorems/1a668571-5b65-58d4-8c43-8dc73610ac10
-- title:
--   Three Flow: family card le
-- statement:
--   A family of sets with cut size `6` whose pairwise unions are a fixed set `W` with cut size `5`
--   and whose complements have cut size at least `5` and no edges between them has at most four
--   members.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L113-L207
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L113-L207

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.family_card_le (M : MG V E) {W : Finset V} (hW : (M.cut W).card = 5) {N : Finset E}
    (A : E → Finset V) (hAW : ∀ q ∈ N, A q ⊆ W) (hA6 : ∀ q ∈ N, (M.cut (A q)).card = 6)
    (hU : ∀ q ∈ N, ∀ q' ∈ N, q ≠ q' → A q ∪ A q' = W)
    (hE : ∀ q ∈ N, ∀ q' ∈ N, q ≠ q' → ebtw M (W \ A q) (W \ A q') = 0)
    (hR : ∀ q ∈ N, 5 ≤ (M.cut (W \ A q)).card) : N.card ≤ 4 := by sorry
