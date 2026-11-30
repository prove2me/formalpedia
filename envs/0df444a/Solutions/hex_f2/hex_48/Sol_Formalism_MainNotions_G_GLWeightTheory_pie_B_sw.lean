-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.pie_B_sw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:21:36.106753+00:00
-- url     : https://prove2.me/submissions/151a9682-b9ab-4847-81cf-177ae4b1fb92

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
import Theorems.hex_46.hex_f3.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_self
import Theorems.hex_f0.hex_34.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_sw_other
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
theorem _root_.solution {n : ℕ} {lam mu : Fin n → ℕ} {j : Fin n} (hj : j ∈ pie_B lam mu)
    (hmax : ∀ k ∈ pie_B lam mu, k ≤ j) (hle : lam (pie_pr j) ≤ mu (pie_pr j)) :
    ∃ h' : (pie_B lam (pie_sw mu j)).Nonempty, (pie_B lam (pie_sw mu j)).max' h' = j := by
  have hj' := pie_mem_B.1 hj
  have hjB : j ∈ pie_B lam (pie_sw mu j) := by
    rw [pie_mem_B, pie_sw_self]
    exact ⟨hj'.1, by omega⟩
  refine ⟨⟨j, hjB⟩, ?_⟩
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    by_contra hlt
    push_neg at hlt
    have hkj : k ≠ j := hlt.ne'
    have hkp : k ≠ pie_pr j := by
      intro e
      have h2 : k.val = j.val - 1 := congrArg Fin.val e
      have h3 : j.val < k.val := hlt
      omega
    have hk' := pie_mem_B.1 hk
    rw [pie_sw_other mu hkj hkp] at hk'
    have h4 := hmax k (pie_mem_B.2 hk')
    exact absurd h4 (not_le.2 hlt)
  · exact Finset.le_max' _ j hjB
end Formalism.MainNotions.G.GLWeightTheory
