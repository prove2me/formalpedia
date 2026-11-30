-- Prove2me | Theorems.hex_2f.hex_68.Thm_Auto_inductPositiveTermsReductionWhitneyProduct
-- name    : Auto.inductPositiveTermsReductionWhitneyProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:49.989694+00:00
-- url     : https://prove2.me/theorems/2f68d4a5-cfe9-583f-a403-b5a8e0a08b4a
-- title:
--   Auto: induct Positive Terms Reduction Whitney Product
-- statement:
--   **Proposition (induct positive terms - reduction variant, Whitney, product-type).**
--
--   Let $a\in A$ and let
--
--   $$
--   M_j=(\psi_{(a(j))})^{\otimes2}
--   $$
--
--   for $j\in\mathbb{Z}$, where $\psi:\mathbb{R}\to\mathbb{R}$ is a Schwartz function satisfying
--
--   $$
--   \operatorname{supp}(\widehat\psi)\subset\operatorname{Ann}_1(1,2^3),
--   $$
--
--   $$
--   |\widehat\psi^{(m)}(\xi)|\le1,
--   \qquad
--   m\in[3),
--   \quad
--   \xi\in\mathbb{R}.
--   $$
--
--   Then, with $\mathbf{M}=(M_j)_{j\in\mathbb{Z}}$,
--
--   $$
--   \|\mathbf{M}\|_{{\rm M}(1)}\le C_{\text{induct positive terms - reduction variant, Whitney,
--   product-type}},
--   $$
--
--   where
--
--   $$
--   C_{\text{induct positive terms - reduction variant, Whitney, product-type}}
--   =2^{12}C_{\text{induct positive terms - reduction variant, Whitney}}.
--   $$
--
--   See also `Auto.inductPositiveTermsReductionWhitneyProduct`,
--   `Auto.inductPositiveTermsReductionWhitney`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6599-L6629
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6599-L6629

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

theorem Auto.inductPositiveTermsReductionWhitneyProduct {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (psi : SchwartzMap ℝ ℝ)
    (hsupport : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 3))
    (hderiv : ∀ m : ℕ, m < 3 → ∀ xi : ℝ,
      ‖iteratedDeriv m (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) xi‖ ≤ 1) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_whitneyProductSequence psi a) ≤
        ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyProduct n) := by sorry
