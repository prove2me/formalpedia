-- Prove2me | solution 1 for Auto.increaseDataGaussianExpansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:56:44.01334+00:00
-- url     : https://prove2.me/submissions/ae212c6c-75ea-4312-9b91-b3957f1415db

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_b5.hex_f9.Thm_Auto_aux_reduction_Crho_nonneg
public import Theorems.hex_77.hex_ef.Thm_Auto_increaseDataBracketDomination
public import Theorems.hex_91.hex_00.Thm_Auto_aux_reductionGaussianExpansion_scales_in_A
public import Theorems.hex_49.hex_ed.Thm_Auto_aux_reductionGaussianExpansion_pair_distance
public import Theorems.hex_bc.hex_bd.Thm_Auto_aux_reductionGaussianExpansion_finite_summable
public import Theorems.hex_e0.hex_f5.Thm_Auto_aux_reductionGaussianExpansion_finite_integrable
public import Theorems.hex_46.hex_1d.Thm_Auto_aux_reductionBracket_to_gaussian_estimate

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) :
    Nonempty (aux_ReductionGaussianExpansionWitness (n := n) D h) := by
  classical
  rcases increaseDataBracketDomination hn D h with ⟨w⟩
  have hC : 0 ≤ C_increaseDataBracketDomination := by
    unfold C_increaseDataBracketDomination
    exact mul_nonneg (by positivity) aux_reduction_Crho_nonneg
  refine ⟨{
    bracket := w
    scales_in_A := fun b hb m r =>
      aux_reductionGaussianExpansion_scales_in_A D h w b hb m r
    pair_distance := fun b hb m =>
      aux_reductionGaussianExpansion_pair_distance D h w b hb m
    estimate := ?_
    series_summable := ?_
    series_integrable := ?_ }⟩
  · intro j v
    exact aux_reductionBracket_to_gaussian_estimate D h w hC j v
  · intro j v
    exact aux_reductionGaussianExpansion_finite_summable w.B w.scales
      (fun b hb => w.scales_in_A b hb) w.orientation j v
  · intro j
    exact aux_reductionGaussianExpansion_finite_integrable w.B w.scales
      (fun b hb => w.scales_in_A b hb) w.orientation j
end Auto
