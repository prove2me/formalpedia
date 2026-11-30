-- Prove2me | solution 1 for Auto.aux_reductionGamma_sMultiplier_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:43.296279+00:00
-- url     : https://prove2.me/submissions/33ee99c6-4add-4bb6-9c5a-6f87ca18f830

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_19.hex_81.Thm_Auto_aux_reductionSigmaScalePair_sqrt
public import Theorems.hex_f3.hex_ae.Thm_Auto_aux_reductionGamma_orientation_last
public import Theorems.hex_52.hex_32.Thm_Auto_aux_reductionGamma_scales_last

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) (j : ℤ) :
    sMultiplier (aux_reductionGamma hn D h w b hb m) (Fin.last 1) j = reductionSigma D h j := by
  funext x
  unfold sMultiplier reductionSigma squareRootGaussianDifference
  rw [dif_pos (aux_reductionGamma_orientation_last hn D h w b hb m)]
  simp_rw [aux_reductionGamma_scales_last hn D h w b hb m]
  simp_rw [aux_reductionSigmaScalePair_sqrt]
end Auto
