-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Coef.thr_JF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:52:20.886131+00:00
-- url     : https://prove2.me/submissions/474f0901-2c67-47d2-8004-5d9282ef8f4c

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_1f.hex_05.Def_CompanionTheory_AutomorphicTheory_BesselSmoothness_BesselSmoothOf
import Definitions.hex_86.hex_bf.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EqShift
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Theorems.hex_4e.hex_4c.Thm_CompanionTheory_WaveGrid_Coef_sq_le_thrX
import Theorems.hex_f5.hex_ff.Thm_CompanionTheory_WaveGrid_Coef_thrX_nonneg
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP PI.UpqRep CompanionTheory.LimBd.Main
open scoped InnerProductSpace
namespace CompanionTheory.WaveGrid.Coef
theorem _root_.solution {C A : ℝ} (k r m : ℕ) (hm : m ≤ CompanionTheory.JfS.NN k r) (hC : 46 ≤ C) (h : C * thrX k r ≤ A) :
    JF.TransportedAlt k r A m := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 := sq_le_thrX k r
  have h2 := mul_le_mul_of_nonneg_right hC (thrX_nonneg k r)
  have hmR : (m : ℝ) ≤ 2 * (2 * (r : ℝ) + k + 1) * (2 * r * (2 * (r : ℝ) + k + 1) + 1) := by
    have : (m : ℝ) ≤ (CompanionTheory.JfS.NN k r : ℝ) := by exact_mod_cast hm
    unfold CompanionTheory.JfS.NN at this
    push_cast at this
    exact this
  unfold JF.TransportedAlt
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  set n : ℝ := 2 * (r : ℝ) + k + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have h4 : 6 * (r : ℝ) * m ≤ 6 * r * (2 * n * (2 * r * n + 1)) := mul_le_mul_of_nonneg_left hmR (by positivity)
  have h5 : (r : ℝ) * n ≤ r * n ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hr
  have h6 : 0 < n ^ 2 := by positivity
  have h7 : 0 ≤ (r : ℝ) * n ^ 2 := by positivity
  have h8 : 0 ≤ (r : ℝ) ^ 2 * n ^ 2 := by positivity
  nlinarith
end CompanionTheory.WaveGrid.Coef
