-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.K.GB.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:39:16.253153+00:00
-- url     : https://prove2.me/submissions/4834e17e-cd6c-45bc-a467-d1c931076485

import Mathlib
import Definitions.hex_40.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Lagr
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_GBTwist
import Theorems.hex_a6.hex_e7.Thm_PositivityTheory_Rg_Sw_WR_K_GB_TW_cpow_eq
import Theorems.hex_2d.hex_5e.Thm_PositivityTheory_Rg_Sw_WR_K_GB_TW_iter_smooth
import Theorems.hex_78.hex_61.Thm_PositivityTheory_Rg_Sw_WR_K_GB_TW_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.K PositivityTheory.Rg.Sw.WR.K.GB
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR
open TW
namespace PositivityTheory.Rg.Sw.WR.K.GB
theorem _root_.solution : Twist := by
  intro n H hH N
  let c0 : ℕ → E n → ℂ := fun j => if j = 0 then H else 0
  have hc0 : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (c0 j) := by
    intro j
    by_cases h : j = 0
    · simp only [c0, h, if_true]; exact hH
    · simp only [c0, h, if_false]; exact contDiff_const
  have hc0s : ∀ j, 1 ≤ j → c0 j = 0 := by
    intro j hj
    simp only [c0, show j ≠ 0 by omega, if_false]
  refine ⟨TDelta^[N] c0, iter_smooth N hc0, ?_⟩
  intro z y
  have h0 : (fun y => ((dP y : ℝ) : ℂ) ^ (-z) * H y) =
      fun y => W z y * ∑ j ∈ Finset.range 1, z ^ j * c0 j y := by
    funext y
    simp [c0, cpow_eq]
  rw [h0, iter z N c0 1 hc0 hc0s, cpow_eq, add_comm 1 (n * N)]
end PositivityTheory.Rg.Sw.WR.K.GB
