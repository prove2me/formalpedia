-- Prove2me | Theorems.hex_3c.hex_30.Thm_Auto_aux_reductionBracket_positive_majorant
-- name    : Auto.aux_reductionBracket_positive_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:53.15215+00:00
-- url     : https://prove2.me/theorems/3c30be21-ccfe-44f0-a412-26922fb536af
-- title:
--   Auto: aux reduction Bracket positive majorant
-- statement:
--   The positive-height analytic bracket majorant.  Diagonal cancellation,
--   the rho mean-difference gain, and the tagged positive-height slot table give
--   the exact $2^{-h/3}$ bound used to build the reduction witness.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4694-L4908
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4694-L4908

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

theorem Auto.aux_reductionBracket_positive_majorant {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (hh : 1 ≤ h) (j : ℤ) (v : RealPlane) :
    |reductionNKernel n D h j v| ≤
      C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑ q ∈ D.triples, ∑ slot : Fin 8,
          aux_reductionBracketTerm D h (q, slot) j v := by sorry
