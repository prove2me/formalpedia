-- Prove2me | solution 1 for Auto.aux_rv_complexTwistedAverageAtScale_sub_expand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:17:14.512484+00:00
-- url     : https://prove2.me/submissions/d0da62ae-6584-4627-8c01-8dded7ea9ee9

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
public import Theorems.hex_0d.hex_15.Thm_Auto_aux_rv_complexTwistedAverage_expand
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
theorem _root_.solution {n : ℕ}
    (a b : ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℂ) (x : rteRealVector n)
    (hinta : ∀ ε : Fin n → Fin 2, Integrable (fun s : ℝ ↦
      (scaleKernel a χ s : ℂ) * ∏ i,
        (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)))
    (hintb : ∀ ε : Fin n → Fin 2, Integrable (fun s : ℝ ↦
      (scaleKernel b χ s : ℂ) * ∏ i,
        (complexComponent ε f i (x + s • coordinateAxis i) : ℂ))) :
    complexTwistedAverageAtScale a χ f x - complexTwistedAverageAtScale b χ f x =
      ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        ((Auto.rteTwistedAverageAtScale a χ (complexComponent ε f) x -
          Auto.rteTwistedAverageAtScale b χ (complexComponent ε f) x : ℝ) : ℂ) := by
  unfold complexTwistedAverageAtScale
  rw [aux_rv_complexTwistedAverage_expand (scaleKernel a χ) f x hinta,
    aux_rv_complexTwistedAverage_expand (scaleKernel b χ) f x hintb]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ε _
  simp only [aux_rte_twistedAverage, aux_rte_twistedAverageAtScale]
  rw [show scaleKernel a χ = fun s ↦ a⁻¹ * χ (a⁻¹ * s) by rfl,
    show scaleKernel b χ = fun s ↦ b⁻¹ * χ (b⁻¹ * s) by rfl]
  push_cast
  ring
end Auto
