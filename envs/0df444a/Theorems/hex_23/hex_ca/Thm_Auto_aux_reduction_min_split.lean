-- Prove2me | Theorems.hex_23.hex_ca.Thm_Auto_aux_reduction_min_split
-- name    : Auto.aux_reduction_min_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:55.736121+00:00
-- url     : https://prove2.me/theorems/23ca7629-2643-5e97-b27f-723c20f6baec
-- title:
--   Auto: aux reduction min split
-- statement:
--   In the horizontal orientation, the mean-difference factor can be charged
--   to either of the two translated bracket bumps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1045-L1071
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1045-L1071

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

theorem Auto.aux_reduction_min_split (lam p w1 : ℝ) (hlam : 0 < lam) :
    min 1 (lam⁻¹ * |p|) ≤
      min 1 ((2 * lam)⁻¹ * |-w1 - p|) +
        min 1 ((2 * lam)⁻¹ * |w1 - p|) := by sorry
