-- Prove2me | Theorems.hex_0d.hex_e8.Thm_Auto_aux_faaDiBruno_positive
-- name    : Auto.aux_faaDiBruno_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:02:32.694156+00:00
-- url     : https://prove2.me/theorems/0de8659c-8e13-5a54-943d-11f03012f894
-- title:
--   Auto: aux faa Di Bruno positive
-- statement:
--   The Auto construction uses the aux faa Di Bruno positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11670-L11790
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11670-L11790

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

theorem Auto.aux_faaDiBruno_positive (N : ℕ) (hN : 0 < N) {nu t xi : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    |iteratedDeriv N (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu - 1) xi| ≤
      C_faaDiBruno N * |xi|⁻¹ ^ 2 := by sorry
