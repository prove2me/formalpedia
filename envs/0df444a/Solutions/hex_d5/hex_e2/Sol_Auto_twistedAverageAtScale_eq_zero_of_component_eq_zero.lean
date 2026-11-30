-- Prove2me | solution 1 for Auto.twistedAverageAtScale_eq_zero_of_component_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:10:09.966699+00:00
-- url     : https://prove2.me/submissions/4c0cce69-6964-4457-8c19-1ef159880197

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
    (t : ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℝ)
    (i : Fin n) (hfi : f i = 0) :
    Auto.rteTwistedAverageAtScale t χ f = 0 := by
  funext x
  unfold Auto.rteTwistedAverageAtScale
  unfold aux_rte_twistedAverageAtScale
  unfold aux_rte_twistedAverage
  change (∫ s : ℝ, t⁻¹ * χ (t⁻¹ * s) *
    ∏ k, f k (x + s • WithLp.toLp 2 (Pi.single k (1 : ℝ)))) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [] with s
  change t⁻¹ * χ (t⁻¹ * s) *
    (∏ k, f k (x + s • WithLp.toLp 2 (Pi.single k (1 : ℝ)))) = (0 : ℝ)
  have hprod : (∏ k, f k (x + s • WithLp.toLp 2 (Pi.single k (1 : ℝ)))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hfi]
  rw [hprod]
  ring
end Auto
