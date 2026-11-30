-- Prove2me | Theorems.hex_2f.hex_e9.Thm_Auto_leftBumpOneShortTwo
-- name    : Auto.leftBumpOneShortTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:47.924721+00:00
-- url     : https://prove2.me/theorems/2fe90e4f-9dfd-5a7a-9e81-4bd71b9b46f7
-- title:
--   Auto: left Bump One Short Two
-- statement:
--   **Lemma.**
--
--   Let $\gamma=\frac12$. For every $k\le-1$ and every strictly increasing sequence of integers
--   $(k_j)_{j\in[J)}$,
--
--   $$
--   \sum_{j\in[J)}2^{(1-\gamma)k}\int_1^2
--   \|A_{2^{k_j}t}(T\varphi_{4,k})\|_2^2\,\tfrac{dt}{t}
--   \le C_{\text{lem:leftbump1\_short2}}J^{\alpha(n)},
--   $$
--
--   where, with
--
--   $$
--   C=\max\bigl(C_{\text{lem:theta\_prim},2},C_{\text{lem:theta\_decay},2},C_{\text{lem:theta\_decay},3}
--   \bigr),
--   $$
--
--   we have
--
--   $$
--   C_{\text{lem:leftbump1\_short2}}
--   =2^4C_{\text{induct positive terms - reduction variant, Whitney}}
--   C_{\text{lem:thetat\_offcenter}}C^2.
--   $$
--
--   See also `Auto.leftBumpOneShortTwo`,
--   `Auto.thetaPrimitive`,
--   `Auto.thetaDecay`,
--   `Auto.inductPositiveTermsReductionWhitney`,
--   `Auto.thetaTOffcenter`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L8253-L8351
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L8253-L8351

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

theorem Auto.leftBumpOneShortTwo {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n)
    (k : ℤ) (hk : k ≤ -1) (J : ℕ) (hJ : 0 < J)
    (ell : aux_dyadicChain J) :
    ∑ j : Fin J,
      ENNReal.ofReal (Real.rpow 2 ((k : ℝ) / 2)) *
        ∫⁻ t in Set.Icc (1 : ℝ) 2,
          ENNReal.ofReal t⁻¹ *
            eLpNorm
              (twistedAverageAtScale ((2 : ℝ) ^ (ell.1 j.castSucc) * t)
                (Auto.aux_T (windowBasedBumpFunctions.phiFour b k))
                (fun i x ↦ f.1 i x))
              2 volume ^ 2 ≤
      ENNReal.ofReal (C_leftBumpOneShortTwo n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
