-- Prove2me | Theorems.hex_3a.hex_3d.Thm_Auto_inductPositiveTermsReductionNonWhitney
-- name    : Auto.inductPositiveTermsReductionNonWhitney
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:58.298314+00:00
-- url     : https://prove2.me/theorems/3a3d7112-fabd-584e-a0b2-80ffeaf70a31
-- title:
--   Auto: induct Positive Terms Reduction Non Whitney
-- statement:
--   **Proposition (induct positive terms - reduction variant, non-Whitney).**
--
--   Let $a\in A$ and let
--
--   $$
--   M_j=({\phi}_{0,a(j-1)}-{\phi}_{1,a(j)})^{\otimes 2}.
--   $$
--
--   Then with $\mathbf{M}=(M_j)_{j\in \mathbb{Z}}$,
--   $$
--   \|\mathbf{M}\|_{\rm M(1)}\le C_{\text{induct positive terms - reduction variant, non-Whitney}},
--   $$
--
--   where $C_{\text{induct positive terms - reduction variant,
--   non-Whitney}}=C_{\text{P:one-scale-estimate-window}}+ 128 \max(1,(C_{\text{Universal pair}}/2\pi)^4)
--   C_{\text{lem:smoothdecay2},2}^2C_{\text{diagonal band - reduction variant}}$.
--
--   See also `Auto.inductPositiveTermsReductionNonWhitney`,
--   `Auto.oneScaleEstimateWindow`,
--   `Auto.uniPair`,
--   `Auto.smoothDecay2`,
--   `Auto.diagonalBandReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3201-L3266
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3201-L3266

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.inductPositiveTermsReductionNonWhitney {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_nonWhitneySequence phi0 phi1 a) ≤
        ENNReal.ofReal C_inductPositiveTermsReductionNonWhitney := by sorry
