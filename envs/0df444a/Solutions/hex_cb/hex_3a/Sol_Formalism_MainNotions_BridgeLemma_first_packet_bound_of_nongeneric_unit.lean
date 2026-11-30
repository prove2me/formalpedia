-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.first_packet_bound_of_nongeneric_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:17:06.724008+00:00
-- url     : https://prove2.me/submissions/9ee4aac6-ebc2-4d28-b8f6-fcec2d89ecd2

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_ed.hex_50.Thm_Formalism_MainNotions_BridgeLemma_first_packet_bound_of_unit_bounds
import Theorems.hex_13.hex_53.Thm_Formalism_MainNotions_BridgeLemma_loop_hypothesis_of_scale_le
import Theorems.hex_97.hex_37.Thm_Formalism_MainNotions_BridgeLemma_scaled_constant_pos
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_29.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_ev_k
import Theorems.hex_2f.hex_62.Thm_Formalism_MainNotions_BridgeLemma_ev_m
import Theorems.hex_38.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_lt_of
import Theorems.hex_cc.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_ownEv_intro
import Theorems.hex_b6.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_sc_L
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps) (g : UniformConstantsAndStatements.Given)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {cL c C : ℝ} (hc : c < cL) (h4 : UniformConstantsAndStatements.admF4 Fm g) (h9 : UniformConstantsAndStatements.admF9 Fm g cL)
    (hN : NGOneF Fm g C) : UniformConstantsAndStatements.ConclusionF1 Fm g c (C + 1) := by
  obtain ⟨x4, H4⟩ := h4
  obtain ⟨x9, H9⟩ := h9
  obtain ⟨xN, HN⟩ := hN
  obtain ⟨xk, _, Hk⟩ := ev_k Fm (max 3 (3 / (cL - c)))
  obtain ⟨xm, _, Hm⟩ := ev_m Fm (sCl Fm / sC' Fm)
  refine ownEv_intro Fm (max (max x4 x9) (max xN (max xk xm))) fun x hx hx1 i => ?_
  have g4 : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have g9 : x9 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have gN : xN ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have gk : xk ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have gm : xm ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  intro hH
  have hD : StandingNumericalData (Fm.D x i) g.C0 := hH.1
  have h0 := hD.2.2.2.2.2.2.2.2.2.2.1
  have h1 := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hk := Hk x gk i
  have hk3 : (3 : ℝ) ≤ ((Fm.D x i).R.k : ℝ) := le_trans (le_max_left _ _) hk
  have hkc : 3 / (cL - c) ≤ ((Fm.D x i).R.k : ℝ) := le_trans (le_max_right _ _) hk
  have hcc : 0 < cL - c := by linarith
  have hlog : 1 ≤ Real.log ((Fm.D x i).R.k : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hk' : 3 ≤ (cL - c) * ((Fm.D x i).R.k : ℝ) * Real.log ((Fm.D x i).R.k : ℝ) := by
    have a1 : 3 ≤ (cL - c) * ((Fm.D x i).R.k : ℝ) := by
      rw [div_le_iff₀ hcc] at hkc; linarith
    nlinarith
  have hL1 : 1 ≤ (Fm.L x i).sc.L := by
    rw [sc_L Fm hx1]
    exact Real.one_le_rpow (one_lt_of Fm hx1).le (eps_pos Fm).le
  have hm2 : (2 : ℝ) ≤ ((Fm.D x i).R.m : ℝ) := by exact_mod_cast (Fm.D x i).R.two_le_m
  have hL : 3 ≤ ((Fm.D x i).R.m : ℝ) ^ 5 * (Fm.L x i).sc.L := by
    have : (32 : ℝ) ≤ ((Fm.D x i).R.m : ℝ) ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hm2 5
    nlinarith
  have hmm : sCl Fm ≤ sC' Fm * ((Fm.D x i).R.m : ℝ) := by
    have := Hm x gm i
    rw [div_le_iff₀ (scaled_constant_pos Fm)] at this
    linarith
  have hprem := loop_hypothesis_of_scale_le (Fm.D x i) (Fm.L x i) hH.2.1 hmm hk3
  exact first_packet_bound_of_unit_bounds (Fm.D x i) (Fm.L x i) h0 h1 (H4 x g4 i hH) (H9 x g9 i hH hprem) (HN x gN i hH) hk' hL
end Formalism.MainNotions.BridgeLemma
