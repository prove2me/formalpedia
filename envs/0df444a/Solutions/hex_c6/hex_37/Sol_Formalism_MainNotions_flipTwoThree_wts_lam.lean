-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.wts_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:27:49.054206+00:00
-- url     : https://prove2.me/submissions/09a99f8c-47b6-460f-a259-a22d97995657

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_flipTwoThree_base_sizes
import Theorems.hex_f8.hex_85.Thm_Formalism_MainNotions_flipTwoThree_top_is_tau_one_place
import Theorems.hex_e5.hex_00.Thm_Formalism_MainNotions_flipTwoThree_five_le_k
import Theorems.hex_f0.hex_a0.Thm_Formalism_MainNotions_flipTwoThree_bT_le_five_quarters_alt
import Theorems.hex_f5.hex_63.Thm_Formalism_MainNotions_flipTwoThree_lam_top
import Theorems.hex_9a.hex_88.Thm_Formalism_MainNotions_flipTwoThree_lam_off
import Theorems.hex_18.hex_2b.Thm_Formalism_MainNotions_flipTwoThree_lam_mid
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
theorem _root_.solution {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (Cn : ℝ) (hCn : 3 ≤ Cn) (u : D.what₂.Word)
    (τ : D.what₂.Tau) :
    (IsTop D τ → L.sc.x * L.sc.b ≤ (lamCol D u τ 0 : ℝ) ∧ (lamCol D u τ 0 : ℝ) ≤ 2 * (L.sc.x * L.sc.b) ∧
      L.sc.b' ≤ -(lamCol D u τ (D.R.k - 1) : ℝ) ∧ -(lamCol D u τ (D.R.k - 1) : ℝ) < 2 * L.sc.b' ∧
      ∀ i, 0 < i → i < D.R.k - 1 → 0 ≤ (lamCol D u τ i : ℝ) ∧ (lamCol D u τ i : ℝ) ≤ L.Sc) ∧
    (¬ IsTop D τ → ∀ i < D.R.k, 0 ≤ (lamCol D u τ i : ℝ) ∧ (lamCol D u τ i : ℝ) ≤ Cn * L.Sc) := by
  obtain ⟨-, -, -, -, -, -, s7⟩ := base_sizes P
  have hx := L.sc.one_lt_alt
  have hk5 : (5 : ℝ) ≤ D.R.k := by exact_mod_cast five_le_k D.R
  have hS0 := L.Sc_pos
  constructor
  · intro hT
    obtain ⟨t, ht⟩ := top_is_tau_one_place D τ hT
    obtain ⟨h1, h2⟩ := lam_top L u τ t ht
    obtain ⟨a1, a2⟩ := L.aT_win t
    have ha : L.sc.a = L.sc.x * L.sc.b := rfl
    have hb0 : 0 < L.sc.b := Real.exp_pos _
    have ha0 : 0 < L.sc.a := by rw [ha]; positivity
    rw [h1, h2, neg_neg, ← ha]
    refine ⟨a1, ?_, L.bT_ge t, ?_, fun i hi0 hik => lam_mid L u τ i hi0 hik⟩
    · refine le_trans a2 ?_
      have : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.a := by
        apply div_le_self ha0.le
        have : (1 : ℝ) ≤ L.sc.x ^ (Scale.A / 2) :=
          Real.one_le_rpow hx.le (by unfold Scale.A; norm_num)
        nlinarith
      linarith
    · have := bT_le_five_quarters_alt P t
      linarith
  · intro hT i hi
    obtain ⟨h1, h2⟩ := lam_off P u τ hT i hi
    exact ⟨h1, le_trans h2 (by nlinarith)⟩
end Formalism.MainNotions.flipTwoThree
