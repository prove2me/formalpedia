-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_power_inverse_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:19:54.665764+00:00
-- url     : https://prove2.me/submissions/2220fd7f-b02a-4961-8501-b7afb08d704f

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_e2.hex_44.Thm_UnitaryProducts_PaperProof_gap_power_inverse_bound
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {ι : Type*} (l : Filter ι) {p : ℝ}
    (hp : p ≤ 3 / 2) (g : ι → ℝ) (hg : ∀ i, 0 < g i ∧ g i ≤ 2) :
    (fun i ↦ g i ^ (2 - 2 * p)) =O[l] (fun i ↦ 1 / g i) := by
  apply Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (3 - 2 * p))
  filter_upwards [] with i
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (hg i).1.le _),
    abs_of_nonneg (one_div_nonneg.mpr (hg i).1.le)]
  simpa only [mul_one_div] using gap_power_inverse_bound hp (hg i).1 (hg i).2
end UnitaryProducts.PaperProof
