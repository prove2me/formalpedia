-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.gaussNorm_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:06:39.710075+00:00
-- url     : https://prove2.me/submissions/0fd67dbc-1fe6-460c-be7b-435a6f5588dd

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le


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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (hle1 : ρ₁ ≤ ρ) (hle2 : ρ ≤ ρ₂)
    (hc1 : ConvergesAt a ρ₁) (hc2 : ConvergesAt a ρ₂) :
    gaussNorm a ρ ≤ max (gaussNorm a ρ₁) (gaussNorm a ρ₂) := by
  have hρ : 0 < ρ := h1.trans_le hle1
  refine gaussNorm_le fun n => ?_
  rcases le_total 0 n with hn | hn
  · exact ((mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ hn hρ.le hle2) (norm_nonneg _)).trans
      (hc2.le_gaussNorm n)).trans (le_max_right _ _)
  · have h3 : ρ ^ n ≤ ρ₁ ^ n := by
      rw [show ρ ^ n = (ρ ^ (-n))⁻¹ by rw [zpow_neg, inv_inv],
        show ρ₁ ^ n = (ρ₁ ^ (-n))⁻¹ by rw [zpow_neg, inv_inv]]
      exact inv_anti₀ (by positivity) (zpow_le_zpow_left₀ (neg_nonneg.2 hn) h1.le hle1)
    exact ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans (hc1.le_gaussNorm n)).trans
      (le_max_left _ _)
end GroundTheory.PAdicHodge.Laurent
