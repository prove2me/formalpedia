-- Prove2me | Theorems.hex_24.hex_6a.Thm_Auto_aux_reductionGamma_terminal_sandwich
-- name    : Auto.aux_reductionGamma_terminal_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:43.418757+00:00
-- url     : https://prove2.me/theorems/246a798c-ff3d-46ad-85ec-213ef7052604
-- title:
--   Auto: aux reduction Gamma terminal sandwich
-- statement:
--   The terminal sandwich kernel is the tensor-square extension of its first
--   Gaussian factor by `reductionSigma`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6386-L6428
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6386-L6428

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

theorem Auto.aux_reductionGamma_terminal_sandwich {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) (j : ℤ) :
    sandwichKernel (aux_reductionGamma hn D h w b hb m)
      (aux_sMultiplierTensorSquare (aux_reductionGamma hn D h w b hb m)) (Fin.last 1) j =
      tensorSquareExtension 2 (by omega) (Fin.last 1)
        (fun x => twoDimensionalGaussian
          (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
          (w.bracket.orientation b) (x.1 0, x.2 0))
        (reductionSigma D h j) := by sorry
