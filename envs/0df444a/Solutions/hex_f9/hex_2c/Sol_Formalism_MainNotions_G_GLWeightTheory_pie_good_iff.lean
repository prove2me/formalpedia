-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.pie_good_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:17:21.810038+00:00
-- url     : https://prove2.me/submissions/4cbc5612-e01a-4b3f-babf-65f277ae4e74

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
import Theorems.hex_3b.hex_18.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_mem_B

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {n : ℕ} (lam mu : Fin n → ℕ) :
    ¬ (pie_B lam mu).Nonempty ↔ ∀ i j : Fin n, i.val + 1 = j.val → mu j ≤ lam i := by
  constructor
  · intro hn i j hij
    by_contra hc
    push_neg at hc
    apply hn
    have hpr : pie_pr j = i := Fin.ext (by show j.val - 1 = i.val; omega)
    exact ⟨j, pie_mem_B.2 ⟨by omega, by rw [hpr]; exact hc⟩⟩
  · rintro h ⟨j, hj⟩
    obtain ⟨hj0, hj1⟩ := pie_mem_B.1 hj
    have h2 := h (pie_pr j) j (by show j.val - 1 + 1 = j.val; omega)
    omega
end Formalism.MainNotions.G.GLWeightTheory
