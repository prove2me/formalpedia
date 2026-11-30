-- Prove2me | solution 1 for Auto.aux_rv_complexEndpointEnergy_complexification_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:22:09.976626+00:00
-- url     : https://prove2.me/submissions/ab57a860-1e4b-4bfc-99f6-dfd196a35fac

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
public import Theorems.hex_5b.hex_06.Thm_Auto_twistedAverageAtScale_sub_memLp
public import Theorems.hex_5c.hex_8d.Thm_Auto_eLpNorm_complexComponent_le
public import Theorems.hex_0f.hex_b1.Thm_Auto_aux_rv_complexEndpointEnergy_complexification_bound
public import Theorems.hex_b1.hex_18.Thm_Auto_aux_rv_complexComponentSchwartz_apply
public import Theorems.hex_e2.hex_70.Thm_Auto_aux_rv_complex_line_integrable_schwartz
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
theorem _root_.solution {n J : ℕ}
    (hn : 2 ≤ n) (p : Fin n → ℝ≥0∞) (t : Fin (J + 1) → ℝ)
    (htpos : ∀ j, 0 < t j)
    (f : Fin n → SchwartzMap (rteRealVector n) ℂ) (B : ℝ≥0∞)
    (hreal : ∀ g : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        B * ∏ i, eLpNorm (g i) (p i) volume ^ 2) :
    complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
      (2 : ℝ≥0∞) ^ (2 * n) *
        (B * ∏ i, eLpNorm (f i) (p i) volume ^ 2) := by
  apply aux_rv_complexEndpointEnergy_complexification_bound t unitIntervalKernel
    (fun i x ↦ f i x) (B * ∏ i, eLpNorm (f i) (p i) volume ^ 2)
  · intro ε j x r
    apply aux_rv_complex_line_integrable_schwartz ε f x
    by_cases hr : r = 0
    · simpa [hr] using htpos j.succ
    · simpa [hr] using htpos j.castSucc
  · intro ε j
    let g : Fin n → SchwartzMap (rteRealVector n) ℝ :=
      aux_rv_complexComponentSchwartz ε f
    have hcomp : (fun i x ↦ g i x) = complexComponent ε (fun i x ↦ f i x) := by
      funext i x
      exact aux_rv_complexComponentSchwartz_apply ε f i x
    have hmem := twistedAverageAtScale_sub_memLp hn g
      (htpos j.succ) (htpos j.castSucc)
    rw [hcomp] at hmem
    exact hmem
  · intro ε
    let g : Fin n → SchwartzMap (rteRealVector n) ℝ :=
      aux_rv_complexComponentSchwartz ε f
    have hcomp : (fun i x ↦ g i x) = complexComponent ε (fun i x ↦ f i x) := by
      funext i x
      exact aux_rv_complexComponentSchwartz_apply ε f i x
    have hcomponentNorm :
        (∏ i, eLpNorm (complexComponent ε (fun i x ↦ f i x) i)
          (p i) volume ^ 2) ≤ ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
      apply Finset.prod_le_prod'
      intro i _
      exact ENNReal.pow_le_pow_left
        (eLpNorm_complexComponent_le ε (fun i x ↦ f i x) (p i) i)
    calc
      endpointEnergy J t unitIntervalKernel (complexComponent ε (fun i x ↦ f i x)) =
          endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) := by rw [hcomp]
      _ ≤ B * ∏ i, eLpNorm (g i) (p i) volume ^ 2 := hreal g
      _ = B * ∏ i, eLpNorm (complexComponent ε (fun i x ↦ f i x) i)
          (p i) volume ^ 2 := by
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        exact congrArg (fun u : rteRealVector n → ℝ ↦ eLpNorm u (p i) volume ^ 2)
          (congrFun hcomp i)
      _ ≤ B * ∏ i, eLpNorm (f i) (p i) volume ^ 2 :=
        mul_le_mul_of_nonneg_left hcomponentNorm bot_le
end Auto
