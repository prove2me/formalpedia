-- Prove2me | solution 1 for FirstPassageLinearTransport.scheduleDensityLower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:45:12.872684+00:00
-- url     : https://prove2.me/submissions/f967ec25-ea87-41a8-a1d6-7fac57023f70

import Definitions.hex_0c.hex_18.Def_FirstPassageLinearTransport_GlobalAssembly
import Definitions.hex_36.hex_2f.Def_FirstPassageLinearTransport_BootstrapSchedule
import Theorems.hex_6d.hex_92.Thm_FirstPassageLinearTransport_rpowLogScheduleIdentity
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_25.hex_0a.Thm_FirstPassageLinearTransport_stageCount_le
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.bootstrapC_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapD_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapSet_zero
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real Topology BigOperators
open Filter
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {chi Dc omega : ℝ} (hchi0 : 0 < chi) (hchi1 : chi ≤ 1)
    (hDc0 : 0 ≤ Dc) (homega0 : 0 ≤ omega) (M : ℕ) :
    Dc * ((M : ℝ) + 4) ^ (-densityGamma omega chi) ≤
      bootstrapD chi Dc (stageCount omega M) := by
  have hM4 : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have hR := stageCount_le homega0 M
  have hp : chi ^ (omega * Real.log ((M : ℝ) + 4)) ≤
      chi ^ (stageCount omega M : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hchi0 hchi1 hR
  rw [rpowLogScheduleIdentity hchi0 hM4,
    Real.rpow_natCast] at hp
  simpa [bootstrapD] using mul_le_mul_of_nonneg_left hp hDc0
end FirstPassageLinearTransport
