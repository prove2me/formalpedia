-- Prove2me | solution 1 for FirstPassageLinearTransport.stageOrbit_le_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:57:20.029606+00:00
-- url     : https://prove2.me/submissions/7391fb0e-3364-40b3-8a21-f33563f1e185

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_3f.hex_b0.Def_FirstPassageLinearTransport_VaryingDensity
import Definitions.hex_37.hex_c7.Def_FirstPassageLinearTransport_Bootstrap
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_ff.hex_84.Thm_FirstPassageLinearTransport_bootstrapSet_succ
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_a2.hex_47.Thm_FirstPassageLinearTransport_stageK_pos
import Theorems.hex_63.hex_09.Thm_FirstPassageLinearTransport_stageK_one_le
import Theorems.hex_4b.hex_16.Thm_FirstPassageLinearTransport_stageMap_le_power
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
import Theorems.hex_25.hex_0e.Thm_FirstPassageLinearTransport_stageOrbit_succ
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_e7.hex_47.Thm_FirstPassageLinearTransport_orbit_pos
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_bc.hex_2e.Thm_FirstPassageLinearTransport_stageMap_is_actual
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero


attribute [local simp] FirstPassageLinearTransport.bootstrapSet_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapD_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapC_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stageClock_zero

set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real Topology BigOperators
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {r eta : ℝ} (p : StageSetup r eta) {R n : ℕ}
    (hn : 0 < n) (hnSet : n ∈ bootstrapSet p R) :
    (stageOrbit p R n : ℝ) ≤
      stageK p ^ R * (n : ℝ) ^ (r ^ R) := by
  induction R generalizing n with
  | zero => simp
  | succ R ih =>
      rw [bootstrapSet_succ] at hnSet
      have hnW : n ∈ extendedWindow p := hnSet.1
      have hmapSet : stageMap p n ∈ bootstrapSet p R := hnSet.2
      have hmapPos : 0 < stageMap p n := by
        rw [stageMap_is_actual]
        exact orbit_pos hn _
      have hIH := ih hmapPos hmapSet
      have hstage := stageMap_le_power p hn hnW
      have hr0 : 0 ≤ r := p.r_pos.le
      have hr1 : r ≤ 1 := p.r_lt_one.le
      have hrPow0 : 0 ≤ r ^ R := pow_nonneg hr0 _
      have hrPow1 : r ^ R ≤ 1 := pow_le_one₀ hr0 hr1
      have hraise :
          (stageMap p n : ℝ) ^ (r ^ R) ≤
            (stageK p * (n : ℝ) ^ r) ^ (r ^ R) :=
        Real.rpow_le_rpow (by positivity) hstage hrPow0
      have hKpow : stageK p ^ (r ^ R) ≤ stageK p := by
        have hlog := Real.rpow_le_rpow_of_exponent_le
          (stageK_one_le p) hrPow1
        simpa [Real.rpow_one] using hlog
      rw [stageOrbit_succ]
      calc
        (stageOrbit p R (stageMap p n) : ℝ) ≤
            stageK p ^ R * (stageMap p n : ℝ) ^ (r ^ R) := hIH
        _ ≤ stageK p ^ R *
            (stageK p * (n : ℝ) ^ r) ^ (r ^ R) :=
          mul_le_mul_of_nonneg_left hraise
            (pow_nonneg (stageK_pos p).le R)
        _ = stageK p ^ R *
            (stageK p ^ (r ^ R) *
              ((n : ℝ) ^ r) ^ (r ^ R)) := by
          rw [Real.mul_rpow (stageK_pos p).le (by positivity)]
        _ ≤ stageK p ^ R *
            (stageK p * ((n : ℝ) ^ r) ^ (r ^ R)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hKpow (by positivity))
            (pow_nonneg (stageK_pos p).le R)
        _ = stageK p ^ (R + 1) * (n : ℝ) ^ (r ^ (R + 1)) := by
          rw [pow_succ, pow_succ, ← Real.rpow_mul (by positivity)]
          ring
end FirstPassageLinearTransport
