-- Prove2me | Theorems.hex_44.hex_5b.Thm_Auto_absDerivFourierPhiThreeLe
-- name    : Auto.absDerivFourierPhiThreeLe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:05:05.699884+00:00
-- url     : https://prove2.me/theorems/445b414a-ffcb-414c-8ec2-0a639cd78152
-- title:
--   Auto: abs Deriv Fourier Phi Three Le
-- statement:
--   **Lemma.**
--
--   Let $m\in[4)$, $k\in\mathbb{Z}$, and $|\xi|\le1$. Then
--
--   $$
--   |\widehat{\varphi_{3,k}}^{(m)}(\xi)|
--   \le C_{\text{lem:abs\_deriv\_ft\_phi3\_le},m},
--   $$
--
--   where for $m=0$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_phi3\_le},0}=4,
--   $$
--
--   for $m=1$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_phi3\_le},1}=28C_{\text{Universal pair}}+4,
--   $$
--
--   for $m=2$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_phi3\_le},2}=96C_{\text{Universal pair}}^2+140C_{\text{Universal
--   pair}}+86,
--   $$
--
--   and, for $m=3$,
--
--   $$
--   C_{\text{lem:abs\_deriv\_ft\_phi3\_le},3}=69\cdot2^4C_{\text{Universal
--   pair}}^2+47\cdot2\cdot5^2C_{\text{Universal pair}}+2^{11}.
--   $$
--
--   See also `Auto.absDerivFourierPhiThreeLe`,
--   `Auto.uniPair`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3019-L3076
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3019-L3076

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.absDerivFourierPhiThreeLe (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m < 4) (k : ℤ) (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    ‖iteratedDeriv m
      (FourierTransform.fourier
        (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) ξ‖ ≤
      C_absDerivFourierPhiThreeLe m := by sorry
