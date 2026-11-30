-- Prove2me | solution 1 for CompanionTheory.WaveGrid.nq_onCut_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:55:45.94566+00:00
-- url     : https://prove2.me/submissions/89f4cda2-1b2c-498c-9162-8bd5758f6069

import Definitions.hex_92.hex_6f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NQText
import Definitions.hex_77.hex_f1.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqMovedExample
import Theorems.hex_9d.hex_f9.Thm_CompanionTheory_WaveGrid_abs_le_of_onCut
import Theorems.hex_18.hex_7a.Thm_CompanionTheory_WaveGrid_den_onCut
import Theorems.hex_4b.hex_ae.Thm_CompanionTheory_WaveGrid_interlaces_of_OK
import Theorems.hex_45.hex_42.Thm_CompanionTheory_WaveGrid_qC_ofReal
import Theorems.hex_d3.hex_c9.Thm_CompanionTheory_WaveGrid_qpoly_eq_of_pos
import Theorems.hex_d2.hex_a7.Thm_Formalism_FourierDecayAlt_P_q_positive_interlacing
import Theorems.hex_2b.hex_64.Thm_GroundTheory_BlockD_FourierDecayAlt_WaveGridLiftGrid_pst_mul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Finset GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid
namespace CompanionTheory.WaveGrid
theorem _root_.solution (P : M.Par) (hOK : P.OK) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (hk : 2 ≤ P.k)
    (lam : ℕ → ℝ) (c g b : ℝ) (hL : PairData P l lam c g b) (Y : ℝ) (hY : I.OnCut P.u P.u' l Y) :
    0 < (M.qC P (Y : ℂ)).re ∧
      Pst P.k P.r lam c Y * Pst P.k P.r lam c (Y + 1) ≤
        b ^ (8 * P.r + 20) / (P.T * P.T') * (M.qC P (Y : ℂ)).re := by
  have hρ := interlaces_of_OK P hOK
  have hq := Formalism.FourierDecayAlt.P.q_positive_interlacing P.k P.u P.u' P.lo l Y P.T P.T' hl1 hlk hρ hY hOK.T_pos hOK.T'_pos
  have hTT : 0 < P.T * P.T' := mul_pos hOK.T_pos hOK.T'_pos
  rw [qC_ofReal, Complex.ofReal_re]
  refine ⟨hq, ?_⟩
  have hden := den_onCut P.k P.u P.u' P.lo l Y hl1 hlk hρ hY
  have hYb : |Y| ≤ b := abs_le_of_onCut P.u P.u' l Y b hY hL.ul_le.1 hL.ul_le.2
  obtain ⟨⟨e, he⟩, e', he'⟩ := hL.pair Y hY
  have hmain := pst_mul_le P.k P.r lam P.u P.u' e e' c g b Y hk hL.c_pos.le
    hL.g_ge hL.b_ge_three hL.b_ge_k hL.b_ge_c hYb hL.lam_le hL.gap he he'
    (fun i h1 h2 => (hden i h1 h2).1) (fun i h1 h2 => (hden i h1 h2).2)
  rw [qpoly_eq_of_pos P.k P.T P.T' P.u P.u' Y hOK.T_pos hOK.T'_pos hq]
  calc _ ≤ b ^ (8 * P.r + 20) * ∏ i ∈ Icc 1 P.k, (|Y + 1 / 2 + P.u i| * |Y + 1 / 2 + P.u' i|) := hmain
    _ = b ^ (8 * P.r + 20) / (P.T * P.T') *
        (P.T * P.T' * ∏ i ∈ Icc 1 P.k, (|Y + 1 / 2 + P.u i| * |Y + 1 / 2 + P.u' i|)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hTT.ne']
      ring
end CompanionTheory.WaveGrid
