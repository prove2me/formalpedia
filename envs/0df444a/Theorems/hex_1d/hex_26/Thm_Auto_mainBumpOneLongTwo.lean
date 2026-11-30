-- Prove2me | Theorems.hex_1d.hex_26.Thm_Auto_mainBumpOneLongTwo
-- name    : Auto.mainBumpOneLongTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:06:04.368948+00:00
-- url     : https://prove2.me/theorems/1d266dbe-8d43-4ae2-ae26-aff98c8d7067
-- title:
--   Auto: main Bump One Long Two
-- statement:
--   **Lemma.**
--
--   For every $J\ge 1$ and every strictly increasing sequence of integers $(m_j)_{j\in[J+1)}$,
--
--   $$
--   \sum_{j\in[J)} \|
--   A_{2^{m_{j}}}(\phi_0)-A_{2^{m_{j+1}}}(\phi_1) \|_{2}^2  \le C_{\text{lem:mainbump1\_long2}}
--   J^{\alpha(n)},
--   $$
--
--   where $C_{\text{lem:mainbump1\_long2}}=2 C_{\text{induct positive terms - reduction variant,
--   non-Whitney, skip terms}}$.
--
--   See also `Auto.mainBumpOneLongTwo`,
--   `Auto.inductPositiveTermsReductionNonWhitneySkip`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2664-L2839
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2664-L2839

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.mainBumpOneLongTwo {n : ℕ} (hn : 2 ≤ n)
    (phi0 phi1 : SchwartzMap ℝ ℝ) (hpair : uniPair phi0 phi1)
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J)
    (k : aux_dyadicChain J) :
    ∑ j : Fin J,
      eLpNorm
        (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.castSucc)) (fun u ↦ phi0 u)
              (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale ((2 : ℝ) ^ (k.1 j.succ)) (fun u ↦ phi1 u)
              (fun i y ↦ f.1 i y) x)
        2 volume ^ 2 ≤
      ENNReal.ofReal (C_mainBumpOneLongTwo n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
