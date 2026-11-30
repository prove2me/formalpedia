-- Prove2me | solution 1 for Formalism.MainNotions.S.first_node_le_b_cubed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:54:28.621455+00:00
-- url     : https://prove2.me/submissions/256e56db-8ea9-46fe-9d05-854da0e8a62a

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_04.hex_dc.Thm_Formalism_MainNotions_S_uOne_succ
import Theorems.hex_fc.hex_4a.Thm_Formalism_MainNotions_S_isTop_iff
import Theorems.hex_f8.hex_dd.Thm_P2M_Formalism_MainNotions_S_w___le_a_6a2d7fabe92e
import Theorems.hex_ee.hex_a9.Thm_Formalism_MainNotions_S_kx_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable (P : ParameterChoice' D L)
include P
namespace Formalism.MainNotions.S
theorem _root_.solution (SzK : SizeK L) (h2 : 2 ≤ XX L) (h3 : 5 / szTh L ≤ XX L) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    uOne D u τ 1 ≤ L.sc.b ^ (3 : ℝ) := by
  have hk := D.R.m_add_three_le_k
  obtain ⟨kb, xb⟩ := kx_le_b L SzK h2 h3
  have hk5 := five_le_k (D := D)
  have hx := L.sc.one_lt_alt
  have hb5 : 5 ≤ L.sc.b := le_trans hk5 kb
  have e1 : uOne D u τ 1 = (((D.hc τ).u ⟨0, k_pos⟩ : ℚ) : ℝ) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, uOne_succ u τ 0 k_pos, D.hcW_first u τ k_pos]
  have e3 : L.sc.b ^ (3 : ℝ) = L.sc.b ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ha : L.sc.a ≤ L.sc.b ^ 2 := by
    unfold Scale.a; rw [sq]; exact mul_le_mul_of_nonneg_right xb (by linarith)
  have hb3 : 2 * L.sc.b ^ 2 + L.sc.b ≤ L.sc.b ^ 3 := by nlinarith [sq_nonneg L.sc.b]
  rw [e1, e3]
  by_cases ht : IsTop D τ
  · obtain ⟨t, ht⟩ := ht
    rw [(L.top_u τ t k_pos ht).1]
    have a := (L.aT_win t).2
    have ha0 : 0 ≤ L.sc.a := by unfold Scale.a; nlinarith
    have hden : 1 ≤ (D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2) := by
      have : 1 ≤ L.sc.x ^ (Scale.A / 2) := Real.one_le_rpow hx.le (by unfold Scale.A; norm_num)
      nlinarith
    have b : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.a := div_le_self ha0 hden
    linarith
  · have a := P.cloud_place_bound τ (by omega) (fun h => ht ((isTop_iff τ).2 h))
    push_cast at a
    have b := (L.cloud_v τ ⟨0, by omega⟩).2
    have c := P.kS_le
    have d := w''_le_a L
    have hS := L.Sc_pos
    have e : 3 * L.Sc ≤ (D.R.k : ℝ) * L.Sc := mul_le_mul_of_nonneg_right (by linarith) hS.le
    have hbb : 0 ≤ L.sc.b ^ 2 := by positivity
    linarith
end Formalism.MainNotions.S
