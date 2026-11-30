-- Prove2me | Theorems.hex_36.hex_cc.Thm_Auto_exponent_polytope
-- name    : Auto.exponent_polytope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:29:33.455353+00:00
-- url     : https://prove2.me/theorems/36ccbd1e-d95e-5641-9987-f607541554f1
-- title:
--   Auto: exponent polytope
-- statement:
--   **Proposition (Range of exponents).**
--
--   Let $p_i\in[1,\infty]$ for $i\in[n)$. The vector $(p_i^{-1})_{i\in[n)}$ belongs to the convex hull
--   of the permutations of
--
--   $$
--   (2^{-2},2^{-3},\ldots,2^{-n},2^{-n})
--   $$
--
--   if and only if
--
--   $$
--   \sum_{i\in[n)}p_i^{-1}=\tfrac12
--   $$
--
--   and, for every nonempty $I\subset[n)$,
--
--   $$
--   \sum_{i\in I}p_i^{-1}\ge 2^{|I|-n-1}.
--   $$
--
--   See also `Auto.exponent_polytope_of_exponents`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1796-L1828
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1796-L1828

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
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.exponent_polytope {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    x ∈ endpointPolytope m ↔
      (∑ i, x i) = 1 / 2 ∧
        ∀ I : Finset (Fin m), I.Nonempty →
          (2 : ℝ) ^ I.card / (2 : ℝ) ^ (m + 1) ≤ ∑ i ∈ I, x i := by sorry
