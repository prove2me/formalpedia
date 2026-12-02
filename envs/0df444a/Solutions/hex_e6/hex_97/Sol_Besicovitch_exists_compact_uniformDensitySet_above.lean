-- Prove2me | solution 1 for Besicovitch.exists_compact_uniformDensitySet_above
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:11.74415+00:00
-- url     : https://prove2.me/submissions/fb8ecd9b-84bb-449f-bc84-6b54aa6fe803

module
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Definitions.hex_37.hex_f3.Def_Besicovitch_Measure_CompactExhaustion
public import Definitions.hex_d8.hex_68.Def_Besicovitch_Measure_UniformDensityCompact
public import Theorems.hex_92.hex_e5.Thm_Besicovitch_monotone_uniformDensitySet
public import Theorems.hex_b1.hex_b4.Thm_Besicovitch_uniformDensitySet_mono_level
public import Theorems.hex_10.hex_b3.Thm_Besicovitch_exists_mem_diagonal_uniformDensitySet_of_lt_lowerOneDensity
public import Theorems.hex_3a.hex_30.Thm_Besicovitch_exists_compact_in_monotone_ae_cover_measure_sdiff_lt_mul
public import Theorems.hex_05.hex_d6.Thm_Besicovitch_measurableSet_uniformDensitySet


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable [BorelSpace X]
variable [SecondCountableTopology X]
variable [CompleteSpace X]
namespace Besicovitch
theorem _root_.solution
    {A : Set X} (hA : MeasurableSet A)
    (hA_pos : 0 < μH[1] A) (hA_finite : μH[1] A ≠ ∞) {sigma alpha : ℝ}
    (hsigma : 0 ≤ sigma) (halpha : 0 < alpha)
    (hdensity : ∀ᵐ x ∂μH[1].restrict A,
      ENNReal.ofReal sigma < lowerOneDensity A x) :
    ∃ (gamma : ℝ) (m : ℕ) (F : Set X),
      sigma < gamma ∧ IsCompact F ∧
      F ⊆ uniformDensitySet (μH[1].restrict A) A gamma m ∧
        μH[1] (A \ F) < ENNReal.ofReal alpha * μH[1] F := by
  letI : IsFiniteMeasure (μH[1].restrict A) := isFiniteMeasure_restrict.mpr hA_finite
  let G : ℕ → Set X := fun n ↦
    uniformDensitySet (μH[1].restrict A) A (sigma + 1 / (n + 1 : ℝ)) n
  have hG_measurable (n : ℕ) : MeasurableSet (G n) :=
    measurableSet_uniformDensitySet _ hA _ _
  have hG_subset (n : ℕ) : G n ⊆ A := fun _ hx ↦ hx.1
  have hG_mono : Monotone G := by
    intro m n hmn x hx
    apply monotone_uniformDensitySet _ _ _ hmn
    apply uniformDensitySet_mono_level ?_ hx
    have hone : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hmn 1
    linarith
  have hcovered : ∀ᵐ x ∂μH[1].restrict A, x ∈ ⋃ n, G n := by
    filter_upwards [ae_restrict_mem hA, hdensity] with x hxA hxDensity
    obtain ⟨n, hn⟩ :=
      exists_mem_diagonal_uniformDensitySet_of_lt_lowerOneDensity hxA hsigma hxDensity
    exact mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨n, F, hF_compact, hFG, herror⟩ :=
    exists_compact_in_monotone_ae_cover_measure_sdiff_lt_mul hA hA_pos hA_finite
      hG_measurable hG_subset hG_mono hcovered (ENNReal.ofReal_pos.2 halpha)
      ENNReal.ofReal_ne_top
  refine ⟨sigma + 1 / (n + 1 : ℝ), n, F, ?_, hF_compact, ?_, herror⟩
  · have : 0 < 1 / (n + 1 : ℝ) := by positivity
    linarith
  exact hFG
end Besicovitch
