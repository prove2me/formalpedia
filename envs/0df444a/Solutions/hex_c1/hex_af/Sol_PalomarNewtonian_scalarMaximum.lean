-- Prove2me | solution 1 for PalomarNewtonian.scalarMaximum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T04:04:59.927361+00:00
-- url     : https://prove2.me/submissions/b0becbdf-e8de-46fa-a153-e64ad615b4c6

module
public import Definitions.hex_07.hex_c2.Def_NewtonianLipschitz
public import Definitions.hex_58.hex_a1.Def_NewtonianLipschitz_Solution_74f12a8
public import Theorems.hex_51.hex_a0.Thm_NewtonianLipschitz_NewtonianPointSource_finiteDifferentialAcceleration_cons
public import Theorems.hex_9e.hex_3c.Thm_NewtonianLipschitz_NewtonianPointSource_finiteDifferentialAcceleration_nil
public import Theorems.hex_c8.hex_9b.Thm_NewtonianLipschitz_candidateCoefficient_eq
public import Theorems.hex_23.hex_85.Thm_NewtonianLipschitz_candidateCoefficient_le_at_criticalPoint
public import Theorems.hex_10.hex_c4.Thm_NewtonianLipschitz_candidateCriticalPoint_spec
public import Theorems.hex_ba.hex_a4.Thm_NewtonianLipschitz_coordinateAbs_apply
public import Theorems.hex_b1.hex_c7.Thm_NewtonianLipschitz_cycleIndex_one
public import Theorems.hex_a4.hex_a9.Thm_NewtonianLipschitz_cycleIndex_two
public import Theorems.hex_43.hex_d0.Thm_NewtonianLipschitz_cycleIndex_zero
public import Theorems.hex_a7.hex_26.Thm_NewtonianLipschitz_cycleVec_one
public import Theorems.hex_a7.hex_46.Thm_NewtonianLipschitz_cycleVec_two
public import Theorems.hex_8c.hex_57.Thm_NewtonianLipschitz_cycleVec_zero
public import Theorems.hex_db.hex_93.Thm_NewtonianLipschitz_normalizedVector_one
public import Theorems.hex_d1.hex_0f.Thm_NewtonianLipschitz_normalizedVector_two
public import Theorems.hex_cc.hex_48.Thm_NewtonianLipschitz_normalizedVector_zero
public import Theorems.hex_2a.hex_04.Thm_NewtonianLipschitz_ofLp_toPhysicalVec3
public import Theorems.hex_4a.hex_4f.Thm_NewtonianLipschitz_stationaryCubic_eq
public import Theorems.hex_ef.hex_2c.Thm_NewtonianLipschitz_stationaryCubic_root_unique_on_unitInterval
public import Theorems.hex_4f.hex_82.Thm_NewtonianLipschitz_swapYZIndex_one
public import Theorems.hex_71.hex_77.Thm_NewtonianLipschitz_swapYZIndex_two
public import Theorems.hex_16.hex_79.Thm_NewtonianLipschitz_swapYZIndex_zero
public import Theorems.hex_0d.hex_cf.Thm_NewtonianLipschitz_swapYZVec_one
public import Theorems.hex_ef.hex_7b.Thm_NewtonianLipschitz_swapYZVec_two
public import Theorems.hex_64.hex_d5.Thm_NewtonianLipschitz_swapYZVec_zero
public import Theorems.hex_a2.hex_de.Thm_NewtonianLipschitz_toPhysicalVec3_apply
public import Theorems.hex_66.hex_95.Thm_NewtonianLipschitz_toPhysicalVec3_zero
attribute [local simp] NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_cons
attribute [local simp] NewtonianLipschitz.NewtonianPointSource.finiteDifferentialAcceleration_nil
attribute [local simp] NewtonianLipschitz.coordinateAbs_apply
attribute [local simp] NewtonianLipschitz.cycleIndex_one
attribute [local simp] NewtonianLipschitz.cycleIndex_two
attribute [local simp] NewtonianLipschitz.cycleIndex_zero
attribute [local simp] NewtonianLipschitz.cycleVec_one
attribute [local simp] NewtonianLipschitz.cycleVec_two
attribute [local simp] NewtonianLipschitz.cycleVec_zero
attribute [local simp] NewtonianLipschitz.normalizedVector_one
attribute [local simp] NewtonianLipschitz.normalizedVector_two
attribute [local simp] NewtonianLipschitz.normalizedVector_zero
attribute [local simp] NewtonianLipschitz.ofLp_toPhysicalVec3
attribute [local simp] NewtonianLipschitz.swapYZIndex_one
attribute [local simp] NewtonianLipschitz.swapYZIndex_two
attribute [local simp] NewtonianLipschitz.swapYZIndex_zero
attribute [local simp] NewtonianLipschitz.swapYZVec_one
attribute [local simp] NewtonianLipschitz.swapYZVec_two
attribute [local simp] NewtonianLipschitz.swapYZVec_zero
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_apply
attribute [local simp] NewtonianLipschitz.toPhysicalVec3_zero



set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
namespace PalomarNewtonian
theorem _root_.solution :
    ∃ t : ℝ,
      (9 / 50 : ℝ) ≤ t ∧
      t ≤ (1 / 5 : ℝ) ∧
      2 * t ^ 3 - 8 * t ^ 2 - 4 * t + 1 = 0 ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        (2 + 6 * s - 2 * s ^ 2) /
          (Real.sqrt (1 + 2 * s ^ 2)) ^ 5 ≤
        (2 + 6 * t - 2 * t ^ 2) /
          (Real.sqrt (1 + 2 * t ^ 2)) ^ 5) ∧
      (∀ u : ℝ,
        (9 / 50 : ℝ) ≤ u →
        u ≤ (1 / 5 : ℝ) →
        2 * u ^ 3 - 8 * u ^ 2 - 4 * u + 1 = 0 →
        u = t) := by
  obtain ⟨hl, hr, hz⟩ := candidateCriticalPoint_spec
  refine ⟨candidateCriticalPoint, hl, hr, ?_, ?_, ?_⟩
  · simpa only [stationaryCubic_eq] using hz
  · intro s hs0 hs1
    have h :=
      candidateCoefficient_le_at_criticalPoint s ⟨hs0, hs1⟩
    simpa only [candidateCoefficient_eq] using h
  · intro u hul hur huz
    apply stationaryCubic_root_unique_on_unitInterval
      u candidateCriticalPoint
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    · simpa only [stationaryCubic_eq] using huz
    · exact hz
end PalomarNewtonian
