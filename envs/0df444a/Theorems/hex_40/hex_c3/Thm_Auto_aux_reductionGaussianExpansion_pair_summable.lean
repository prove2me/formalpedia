-- Prove2me | Theorems.hex_40.hex_c3.Thm_Auto_aux_reductionGaussianExpansion_pair_summable
-- name    : Auto.aux_reductionGaussianExpansion_pair_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:14.450883+00:00
-- url     : https://prove2.me/theorems/40c35ca8-0ed2-597d-ad32-70985a75c9f8
-- title:
--   Auto: aux reduction Gaussian Expansion pair summable
-- statement:
--   Pointwise convergence of the Gaussian expansion associated with one base
--   scale pair.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5350-L5389
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5350-L5389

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

theorem Auto.aux_reductionGaussianExpansion_pair_summable
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v) := by sorry
