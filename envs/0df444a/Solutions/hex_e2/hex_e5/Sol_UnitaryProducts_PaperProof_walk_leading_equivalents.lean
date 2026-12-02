-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_leading_equivalents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:23:25.460874+00:00
-- url     : https://prove2.me/submissions/f632dc27-c0fe-463e-9f7e-13840c94c5d0

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Theorems.hex_d6.hex_ee.Thm_UnitaryProducts_PaperProof_walk_coefficient_equivalents
public import Theorems.hex_c9.hex_c0.Thm_UnitaryProducts_PaperProof_walk_leading_limit
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walk_square (2 * π - θ))
      (fun θ ↦ walk_leading (2 * π - θ)) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun θ ↦ walk_leading (2 * π - θ))
      (fun θ ↦ (8 / π + 5 * π / 2 + 2) / θ ^ 3) := by
  have hlead : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun θ ↦ walk_leading (2 * π - θ))
      (fun θ ↦ (8 / π + 5 * π / 2 + 2) / θ ^ 3) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    have h := walk_leading_limit.div_const (8 / π + 5 * π / 2 + 2)
    rw [div_self (by positivity : (8 / π + 5 * π / 2 + 2 : ℝ) ≠ 0)] at h
    simpa only [Pi.div_def, div_div_eq_mul_div] using h
  exact ⟨walk_coefficient_equivalents.2.2.trans hlead.symm, hlead⟩
end UnitaryProducts.PaperProof
