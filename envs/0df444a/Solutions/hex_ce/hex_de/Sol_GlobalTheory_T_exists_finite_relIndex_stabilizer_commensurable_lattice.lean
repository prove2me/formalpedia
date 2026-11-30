-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_relIndex_stabilizer_commensurable_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:20.70916+00:00
-- url     : https://prove2.me/submissions/8d67c851-32a5-4cab-9a61-16f7ab595dd6

import Mathlib
import Definitions.hex_e1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRelIndexStabilizerCommensurableLatti
import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_34.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRelIndexStabilizerCommensurableLattiStatement
import Theorems.hex_8b.hex_4b.Thm_GlobalTheory_LatticeCongr_exists_relIndex_ne_zero_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] {r : ℕ} (Λ Λ' : Submodule (𝓞 E) (Fin r → E)) (n : ℕ), 0 < n → Λ.FG → (∀ v ∈ Λ', (n : E) • v ∈ Λ) → (∀ v ∈ Λ, (n : E) • v ∈ Λ') → ∀ G : Subgroup (GL (Fin r) E), (∀ γ ∈ G, ∀ x, x ∈ Λ ↔ (γ : Matrix (Fin r) (Fin r) E).mulVec x ∈ Λ) → ∃ K : Subgroup (GL (Fin r) E), K.relIndex G ≠ 0 ∧ ∀ γ ∈ K, ∀ x, x ∈ Λ' ↔ (γ : Matrix (Fin r) (Fin r) E).mulVec x ∈ Λ' := by
  first | exact @GlobalTheory.LatticeCongr.exists_relIndex_ne_zero_stab | exact GlobalTheory.LatticeCongr.exists_relIndex_ne_zero_stab | (intros; apply GlobalTheory.LatticeCongr.exists_relIndex_ne_zero_stab <;> assumption)
end _root_.GlobalTheory.T
