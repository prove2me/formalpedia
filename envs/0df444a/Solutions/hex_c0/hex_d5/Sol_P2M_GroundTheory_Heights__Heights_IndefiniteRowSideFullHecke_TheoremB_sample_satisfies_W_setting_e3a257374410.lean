-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_satisfies_W_setting_e3a257374410
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:28.724067+00:00
-- url     : https://prove2.me/submissions/81b77eb2-8f5e-4cba-8d01-34dfd4ae764c

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg
import Theorems.hex_85.hex_10.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_lamK_mem_b9bbafc857a5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
theorem _root_.solution (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (sampleSystem a ha₀ ha₁).TheoremWSetting (1 / 8) 0 lamK 1000 := by
  refine ⟨⟨1 / 8, by push_cast; ring⟩, by norm_num, by norm_num, lamK_mem.2, lamK_mem.1, ?_⟩
  show 20 * (Fintype.card (Fin 3) : ℝ) * (1 + 2 * ‖(0 : Fin 3 × Fin 2 → ℝ)‖) /
      (1 / 8 * min (min (1 / 2) 1) 1) ≤ ((1000 : ℕ) : ℝ)
  norm_num
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
