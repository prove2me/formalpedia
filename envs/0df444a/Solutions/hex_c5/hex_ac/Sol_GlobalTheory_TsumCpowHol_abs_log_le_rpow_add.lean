-- Prove2me | solution 1 for GlobalTheory.TsumCpowHol.abs_log_le_rpow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:58.425182+00:00
-- url     : https://prove2.me/submissions/e1110b22-ec88-4920-a2a2-cf50099ec3e8

import Mathlib
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open GlobalTheory GlobalTheory.TsumCpowHol
namespace GlobalTheory.TsumCpowHol
theorem _root_.solution (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    |Real.log c| ≤ (c ^ δ + c ^ (-δ)) / δ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc δ)
  have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc (-δ))
  rw [Real.log_rpow hc] at h1 h2
  have h3 := Real.rpow_pos_of_pos hc δ
  have h4 := Real.rpow_pos_of_pos hc (-δ)
  rw [le_div_iff₀ hδ]
  rcases abs_cases (Real.log c) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
end GlobalTheory.TsumCpowHol
