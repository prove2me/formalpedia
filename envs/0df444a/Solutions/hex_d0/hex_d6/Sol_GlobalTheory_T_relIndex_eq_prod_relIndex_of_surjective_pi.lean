-- Prove2me | solution 1 for GlobalTheory.T.relIndex_eq_prod_relIndex_of_surjective_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:27:42.615627+00:00
-- url     : https://prove2.me/submissions/7abdc7fd-93ec-433f-8540-ff5e0301afd0

import Mathlib
import Definitions.hex_5d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexPreimagePiEqProd
import Mathlib
import Definitions.hex_6b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexPreimagePiEqProdStatement
import Theorems.hex_3a.hex_70.Thm_GlobalTheory_relIndex_preimage_pi_eq_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] {r : ℕ} {H : Fin r → Type} [∀ i, Group (H i)] (φ : G →* ((i : Fin r) → H i)) (U U' : Subgroup G) (K J : (i : Fin r) → Subgroup (H i)), (∀ i, J i ≤ K i) → (∀ g ∈ U, ∀ i, φ g i ∈ K i) → (∀ x : (i : Fin r) → H i, (∀ i, x i ∈ K i) → ∃ g ∈ U, φ g = x) → (∀ g, g ∈ U' ↔ g ∈ U ∧ ∀ i, φ g i ∈ J i) → U'.relIndex U = ∏ i, (J i).relIndex (K i) := by
  first | exact @GlobalTheory.relIndex_preimage_pi_eq_prod | exact GlobalTheory.relIndex_preimage_pi_eq_prod | (intros; apply GlobalTheory.relIndex_preimage_pi_eq_prod <;> assumption)
end _root_.GlobalTheory.T
