-- Prove2me | solution 1 for FirstPassageLinearTransport.two_pow_not_mem_initialWindowGood
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:39:30.317795+00:00
-- url     : https://prove2.me/submissions/2fe178be-5e05-453f-8690-1418767ad2fb

import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_55.hex_b4.Def_FirstPassageLinearTransport_TimeSupportTransport
import Definitions.hex_5c.hex_87.Def_FirstPassageLinearTransport_ShrinkingBarrierCore
import Theorems.hex_93.hex_1e.Thm_FirstPassageLinearTransport_StageSetup_lowerTolerance_M0
import Theorems.hex_63.hex_36.Thm_FirstPassageLinearTransport_orbit_two_pow
import Theorems.hex_7d.hex_8b.Thm_FirstPassageLinearTransport_centralScale_mul_twoPow_eq
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_4a.hex_2e.Thm_FirstPassageLinearTransport_mem_lossFilteredTaggedFiber
import Theorems.hex_7a.hex_bb.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSources
import Theorems.hex_8f.hex_2a.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSourcesAtTimes
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTaggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSources
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSourcesAtTimes
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero


attribute [local simp] FirstPassageLinearTransport.StageSetup.lowerTolerance_M0

set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (htA : t < a0) :
    2 ^ q ∉ initialWindowGood t := by
  intro hgood
  have hlog : Nat.log 2 (2 ^ q) = q := Nat.log_pow (by norm_num) q
  have henv := hgood q (by simp [hlog])
  have hlower :
      centralOrbitScale q * (((2 ^ q : ℕ) : ℝ) ^ (1 - t)) ≤ 1 := by
    simpa [orbit_two_pow] using henv.1
  rw [centralScale_mul_twoPow_eq] at hlower
  have hexp : 0 < (a0 - t) * (q : ℝ) := by
    exact mul_pos (sub_pos.mpr htA) (by exact_mod_cast hq)
  exact (not_lt_of_ge hlower) (Real.one_lt_rpow (by norm_num) hexp)
end FirstPassageLinearTransport
