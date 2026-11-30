-- Prove2me | solution 2 for Auto.pseries_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:01:16.824137+00:00
-- url     : https://prove2.me/submissions/fcfec715-a517-4902-adc5-3eb0246ab669

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_bc.hex_15.Thm_Auto_pseries_le_one_add_integral
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {p : ℝ} (hp : 1 < p) (J : ℕ) :
    (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤ p / (p - 1) := by
  by_cases hJ : J = 0
  · subst J
    simpa using (div_nonneg (by linarith) (by linarith))
  have hJpos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr hJ
  calc
    (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤
        1 + ∫ x in (1 : ℝ)..(J : ℝ), x ^ (-p) :=
      pseries_le_one_add_integral hp J hJpos
    _ = 1 + ((J : ℝ) ^ ((-p) + 1) - (1 : ℝ) ^ ((-p) + 1)) / ((-p) + 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, by
        rw [Set.uIcc_of_le (by exact_mod_cast hJpos)]
        simp only [Set.mem_Icc, not_and_or]
        exact Or.inl (by norm_num)⟩)]
    _ ≤ p / (p - 1) := by
      have hdenom : 0 < p - 1 := by linarith
      have hpow : 0 ≤ (J : ℝ) ^ ((-p) + 1) :=
        Real.rpow_nonneg (by positivity) _
      rw [Real.one_rpow]
      have hrewrite : -p + 1 = -(p - 1) := by ring
      rw [hrewrite, div_neg]
      rw [hrewrite] at hpow
      have hident : 1 + -(((J : ℝ) ^ (-(p - 1)) - 1) / (p - 1)) =
          (p - (J : ℝ) ^ (-(p - 1))) / (p - 1) := by
        field_simp
        ring
      rw [hident]
      exact (div_le_div_iff_of_pos_right hdenom).mpr (by linarith)
end Auto
