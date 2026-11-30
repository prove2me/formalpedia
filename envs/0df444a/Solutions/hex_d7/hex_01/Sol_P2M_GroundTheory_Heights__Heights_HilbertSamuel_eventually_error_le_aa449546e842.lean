-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventually_error_le_aa449546e842
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:07:44.474216+00:00
-- url     : https://prove2.me/submissions/041ab0f3-5ea8-4960-b7c6-4afffd2ceed3

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
import Theorems.hex_08.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBigO_natCast_add_one_c53fc2c5fdd4
import Theorems.hex_f1.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isLittleO_natCast_pow_pow_5940cddaf965
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (D : ℕ) (C c : ℝ) (hc : 0 ≤ c) (r : ℕ → ℕ)
    (hr : ∀ n, (r n : ℝ) ≤ C * ((n : ℝ) + 1) ^ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log 6 + (r n : ℝ) * Real.log (1 + r n * c) ≤
      ε * ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by
  set C₀ := max C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  set k := C₀ * c with hk
  have hk0 : 0 ≤ k := mul_nonneg hC₀0 hc

  have hbound : ∀ n : ℕ, (r n : ℝ) * Real.log (1 + r n * c) ≤
      C₀ * ((n : ℝ) + 1) ^ D * (Real.log (1 + k) + D * Real.log ((n : ℝ) + 1)) := by
    intro n
    have hm1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ D := one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have hrn : (r n : ℝ) ≤ C₀ * ((n : ℝ) + 1) ^ D :=
      (hr n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hlog0 : 0 ≤ Real.log (1 + r n * c) := Real.log_nonneg (by nlinarith [(r n).cast_nonneg (α := ℝ)])
    have hlog : Real.log (1 + r n * c) ≤ Real.log (1 + k) + D * Real.log ((n : ℝ) + 1) := by
      have h1 : 1 + (r n : ℝ) * c ≤ (1 + k) * ((n : ℝ) + 1) ^ D := by
        have : (r n : ℝ) * c ≤ k * ((n : ℝ) + 1) ^ D := by
          rw [hk, mul_assoc, mul_comm c, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hrn hc
        nlinarith
      calc Real.log (1 + r n * c) ≤ Real.log ((1 + k) * ((n : ℝ) + 1) ^ D) :=
            Real.log_le_log (by nlinarith [(r n).cast_nonneg (α := ℝ)]) h1
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    calc (r n : ℝ) * Real.log (1 + r n * c) ≤ C₀ * ((n : ℝ) + 1) ^ D * Real.log (1 + r n * c) :=
          mul_le_mul_of_nonneg_right hrn hlog0
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

  have hpow : (fun n : ℕ => ((n : ℝ) + 1) ^ D) =O[atTop] fun n : ℕ => (n : ℝ) ^ D :=
    isBigO_natCast_add_one.pow D
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1) := by
    simpa using isLittleO_natCast_pow_pow (p := 0) (q := D + 1) (Nat.succ_pos D)
  have h2 : (fun n : ℕ => ((n : ℝ) + 1) ^ D) =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1) :=
    hpow.trans_isLittleO (isLittleO_natCast_pow_pow (Nat.lt_succ_self D))
  have hlogn : (fun n : ℕ => Real.log ((n : ℝ) + 1)) =o[atTop] fun n : ℕ => (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact (Real.isLittleO_log_id_atTop.comp_tendsto ht).trans_isBigO isBigO_natCast_add_one
  have h3 : (fun n : ℕ => ((n : ℝ) + 1) ^ D * Real.log ((n : ℝ) + 1)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1) := by
    have := hpow.mul_isLittleO hlogn
    refine this.congr_right ?_
    intro n
    rw [pow_succ]
  have hB : (fun n : ℕ => Real.log 6 +
      C₀ * ((n : ℝ) + 1) ^ D * (Real.log (1 + k) + D * Real.log ((n : ℝ) + 1))) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1) := by
    have := (h1.const_mul_left (Real.log 6)).add
      ((h2.const_mul_left (C₀ * Real.log (1 + k))).add (h3.const_mul_left (C₀ * D)))
    refine this.congr_left ?_
    intro n
    ring
  have hF : (0 : ℝ) < ((D + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  filter_upwards [hB.def (div_pos hε hF)] with n hn
  have hpos : 0 ≤ (n : ℝ) ^ (D + 1) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos] at hn
  calc Real.log 6 + (r n : ℝ) * Real.log (1 + r n * c)
      ≤ Real.log 6 + C₀ * ((n : ℝ) + 1) ^ D * (Real.log (1 + k) + D * Real.log ((n : ℝ) + 1)) := by
        linarith [hbound n]
    _ ≤ |Real.log 6 + C₀ * ((n : ℝ) + 1) ^ D * (Real.log (1 + k) + D * Real.log ((n : ℝ) + 1))| :=
        le_abs_self _
    _ ≤ ε / ((D + 1).factorial : ℝ) * (n : ℝ) ^ (D + 1) := hn
    _ = ε * ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by ring
end GroundTheory.Heights₂.Heights.HilbertSamuel
