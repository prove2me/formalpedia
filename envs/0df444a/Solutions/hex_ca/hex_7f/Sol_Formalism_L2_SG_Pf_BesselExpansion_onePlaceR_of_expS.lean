-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.onePlaceR_of_expS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:49:02.988817+00:00
-- url     : https://prove2.me/submissions/f240300f-cef6-4d97-a11c-4c3be912d560

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8f.hex_08.Thm_Formalism_MainNotions_RotatedPoints_b_pos_of_dataR
import Theorems.hex_4c.hex_cf.Thm_Formalism_MainNotions_RotatedPoints_sqrt_sq_enn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution {Ch Cg dist dist' dinf' C1 C2 p : ℝ} {A e : ℕ}
    {P : ∀ (T T' : ℕ) (b : ℝ), BData D Ch Cg T T' b dist → Prop}
    (hCg : 2 ≤ Cg) (hQ : QExpAtS D Ch Cg dist P dist' dinf' A C1 e p) (hB : BpRealS D Ch Cg dist' dinf' A C2 e) :
    OnePlaceR D Ch Cg dist P A (2 * C1 + C2) e p := by
  intro T T' b X hP γ hγ v
  obtain ⟨n, a, L', f', μ', ha, hsum, hok, hJ, hexp⟩ := hQ T T' b X hP γ hγ v
  have hb := b_pos_of_dataR hCg X v
  set K : ENNReal := ENNReal.ofReal (b ^ (C2 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e) *
    max 1 (1 / absV D v (Gglob D T T' γ)) ^ A) with hK
  set J : ENNReal := jNorm2 (X.L v) (X.f v) (X.μsec v) with hJdef
  have hterm : ∀ i, (ENNReal.ofReal (nLoc D T T' v γ) * orbSq (L' i) (f' i) (turnPt (ptLoc D v γ))) ^ ((1 : ℝ) / 2) ≤
      (K * J) ^ ((1 : ℝ) / 2) := by
    intro i
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    exact (hB T T' b v (L' i) (f' i) (μ' i) (hok i) γ hγ).trans (mul_le_mul_of_nonneg_left (hJ i) bot_le)
  have hsum' : ∑ i, ENNReal.ofReal (a i) *
      (ENNReal.ofReal (nLoc D T T' v γ) * orbSq (L' i) (f' i) (turnPt (ptLoc D v γ))) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (∑ i, a i) * (K * J) ^ ((1 : ℝ) / 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) bot_le
  have hsq := pow_le_pow_left₀ bot_le hsum' 2
  rw [mul_pow, sqrt_sq_enn] at hsq
  have hA : ENNReal.ofReal (∑ i, a i) ^ 2 ≤ ENNReal.ofReal (b ^ (2 * C1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e)) := by
    rw [← ENNReal.ofReal_pow (Finset.sum_nonneg fun i _ => ha i)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∑ i, a i) ^ 2 ≤ (b ^ (C1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha i) hsum 2
      _ = b ^ (2 * C1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
          congr 1
          push_cast
          ring
  have hfin : ENNReal.ofReal (b ^ (2 * C1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e)) * K =
      ENNReal.ofReal (b ^ ((2 * C1 + C2) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e) *
        max 1 (1 / absV D v (Gglob D T T' γ)) ^ A) := by
    rw [hK, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), ← mul_assoc, ← Real.rpow_add hb]
    congr 3
    ring
  calc _ ≤ _ := hexp
    _ ≤ ENNReal.ofReal (∑ i, a i) ^ 2 * (K * J) := hsq
    _ ≤ ENNReal.ofReal (b ^ (2 * C1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ e)) * (K * J) := mul_le_mul_of_nonneg_right hA bot_le
    _ = _ := by rw [← mul_assoc, hfin]
end Formalism.L2.SG.Pf.BesselExpansion
