-- Prove2me | solution 1 for UnitaryProducts.Prose.commuting_trapezoidal_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:27.088386+00:00
-- url     : https://prove2.me/submissions/7bd2b6e7-f110-4721-b1b6-f4b53d767f09

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_1e.hex_25.Thm_UnitaryProducts_Prose_commuting_evol_mul
public import Theorems.hex_39.hex_7b.Thm_UnitaryProducts_Prose_commuting_unitProduct
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t)) :
    evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) =
      evol ((1 / 2 : ℝ) • H 0 + (∑ j ∈ Finset.Ico 1 T, H (j / T)) +
        (1 / 2 : ℝ) • H 1) 1 := by
  have hsample (j : ℕ) (hj : j < T) : (j : ℝ) / T ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hT)).mpr ?_⟩
    exact_mod_cast hj.le
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsum1 : Commute (H 1) (∑ j ∈ Finset.range T, H (j / T)) :=
    Commute.sum_right _ _ _ fun j hj ↦ hc 1 hone _ (hsample j (Finset.mem_range.mp hj))
  have hsum0 : Commute (∑ j ∈ Finset.range T, H (j / T)) (H 0) :=
    Commute.sum_left _ _ _ fun j hj ↦ hc _ (hsample j (Finset.mem_range.mp hj)) 0 hzero
  have hend : Commute (H 1) (H 0) := hc 1 hone 0 hzero
  rw [commuting_unitProduct hT hc, commuting_evol_mul hsum1, one_smul,
    commuting_evol_mul ((hend.smul_left (1 / 2 : ℝ)).add_left hsum0), one_smul,
    Finset.sum_Ico_eq_sub _ hT]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_div]
  congr 1
  module
end UnitaryProducts.Prose
