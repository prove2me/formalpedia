-- Prove2me | Theorems.hex_10.hex_91.Thm_Auto_constantFaaDiBruno
-- name    : Auto.constantFaaDiBruno
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:53:55.640137+00:00
-- url     : https://prove2.me/theorems/1091743b-e8bf-5869-ab0f-ea87fbc2ff60
-- title:
--   Auto: constant Faa Di Bruno
-- statement:
--   **Lemma (constant $C_{\text{L:faa-di-bruno},N}$).**
--
--   For every $N\in\mathbb{N}$,
--
--   $$
--   C_{\text{L:faa-di-bruno},N}\le2^{10(N+1)^3}.
--   $$
--
--   Moreover,
--
--   $$
--   C_{\text{L:faa-di-bruno},0}\le72,\qquad
--   C_{\text{L:faa-di-bruno},1}<2^{15},\qquad
--   C_{\text{L:faa-di-bruno},2}<2^{34},\qquad
--   C_{\text{L:faa-di-bruno},3}<2^{58}.
--   $$
--
--   See also `Auto.faaDiBruno`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12807-L12820
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12807-L12820

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.constantFaaDiBruno (N : ℕ) :
    C_faaDiBruno N ≤ (2 : ℝ) ^ (10 * (N + 1) ^ 3) ∧
      C_faaDiBruno 0 ≤ 72 ∧ C_faaDiBruno 1 < (2 : ℝ) ^ 15 ∧
        C_faaDiBruno 2 < (2 : ℝ) ^ 34 ∧ C_faaDiBruno 3 < (2 : ℝ) ^ 58 := by sorry
