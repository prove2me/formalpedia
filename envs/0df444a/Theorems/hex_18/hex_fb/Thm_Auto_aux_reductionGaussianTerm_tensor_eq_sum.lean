-- Prove2me | Theorems.hex_18.hex_fb.Thm_Auto_aux_reductionGaussianTerm_tensor_eq_sum
-- name    : Auto.aux_reductionGaussianTerm_tensor_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:22.03723+00:00
-- url     : https://prove2.me/theorems/18fb013f-1d14-4386-9563-53363244bd22
-- title:
--   Auto: aux reduction Gaussian Term tensor eq sum
-- statement:
--   Expanding one tensor-square Gaussian majorant into its finite family of
--   terminal sandwich kernels.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6897-L6919
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6897-L6919

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionGaussianTerm_tensor_eq_sum {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (N : ℕ) (j : ℤ) :
    tensorSquareExtension 2 (by omega) (Fin.last 1)
      (aux_reductionGaussianTerm D h w N j) (reductionSigma D h j) =
      fun y => ∑ b ∈ w.bracket.B.attach,
        (C_increaseDataGaussianExpansion * Real.rpow 2 (-((h : ℝ) / 3)) *
          gaussianExpansionWeight (aux_reductionFinTwoNatEnum N)) *
        sandwichKernel (aux_reductionGamma hn D h w b.1 b.2 (aux_reductionFinTwoNatEnum N))
          (aux_sMultiplierTensorSquare
            (aux_reductionGamma hn D h w b.1 b.2 (aux_reductionFinTwoNatEnum N)))
          (Fin.last 1) j y := by sorry
