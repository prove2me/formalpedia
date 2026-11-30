-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.weights_in_short_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:14:46.787059+00:00
-- url     : https://prove2.me/submissions/5562698d-eac1-44f6-afff-f641572ad20e

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_flipTwoThree_base_sizes
import Theorems.hex_f8.hex_85.Thm_Formalism_MainNotions_flipTwoThree_top_is_tau_one_place
import Theorems.hex_99.hex_a6.Thm_Formalism_MainNotions_flipTwoThree_base_sizes2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hX : L.sc.x ≤ L.sc.X') (τ : D.what₂.Tau) :
    ∃ lo : ℝ, L.sc.w'' D.R.n ≤ lo ∧ (∀ j, 1 ≤ j → j ≤ D.R.m → lo ≤ wj D j τ ∧ wj D j τ ≤ lo + L.etaSz + 1) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := base_sizes P
  obtain ⟨r1, r2, r3⟩ := base_sizes2 P hX
  have hx := L.sc.one_lt_alt
  have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self s7.le hx.le
  by_cases hT : IsTop D τ
  · obtain ⟨t, ht⟩ := top_is_tau_one_place D τ hT
    refine ⟨(L.bT t : ℝ) + L.sc.b' / L.sc.x, ?_, fun j h1 h2 => ?_⟩
    · have := L.bT_ge t
      linarith
    · obtain ⟨a, b⟩ := L.win_top j h1 h2 τ t ht
      exact ⟨a, by linarith⟩
  · by_cases hTh : IsThick D τ
    · exact ⟨L.sc.b, by linarith, fun j h1 h2 => L.win_thick j h1 h2 τ hTh⟩
    · refine ⟨L.sc.w'' D.R.n, le_refl _, fun j h1 h2 => ?_⟩
      obtain ⟨a, b⟩ := L.win_thin j h1 h2 τ ⟨(D.eTau τ).2, hT, hTh⟩
      exact ⟨a, by linarith⟩
end Formalism.MainNotions.flipTwoThree
