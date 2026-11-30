-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.wts_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:47:12.958749+00:00
-- url     : https://prove2.me/submissions/5bd4c00a-68f6-4b2d-933d-800a5d8049b1

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_80.hex_b7.Thm_Formalism_MainNotions_flipTwoThree_wJ_real
import Theorems.hex_f9.hex_5f.Thm_Formalism_MainNotions_flipTwoThree_weights_in_short_window

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hX : L.sc.x ≤ L.sc.X')
    (u : D.what₂.Word) (τ : D.what₂.Tau) : ((wJ D u τ (D.R.m - 1) - wJ D u τ 0 : ℚ) : ℝ) ≤ L.etaSz := by
  have hm := D.R.two_le_m
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast hm
  have ht0 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have hm1c : ((D.R.m - 1 : ℕ) : ℝ) = (D.R.m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hmm : D.R.m - 1 + 1 = D.R.m := by omega
  push_cast
  rw [wJ_real D u τ 0 (by omega), wJ_real D u τ (D.R.m - 1) (by omega), hm1c, hmm]
  obtain ⟨lo, l1, l2⟩ := weights_in_short_window P hX τ
  have h1 := (l2 1 (le_refl _) (by omega)).1
  have h2 := (l2 D.R.m (by omega) (le_refl _)).2
  have hprod : 1 ≤ ((D.R.m : ℝ) - 1) * ((D.R.t : ℝ) + 1) := by nlinarith
  push_cast
  nlinarith
end Formalism.MainNotions.flipTwoThree
