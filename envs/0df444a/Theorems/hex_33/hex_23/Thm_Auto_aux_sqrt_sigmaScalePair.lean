-- Prove2me | Theorems.hex_33.hex_23.Thm_Auto_aux_sqrt_sigmaScalePair
-- name    : Auto.aux_sqrt_sigmaScalePair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:01.950135+00:00
-- url     : https://prove2.me/theorems/3323938d-1c35-5fdd-b475-55bf384d2340
-- title:
--   Auto: aux sqrt sigma Scale Pair
-- statement:
--   The Auto construction uses the aux sqrt sigma Scale Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L164-L185
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L164-L185

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_sqrt_sigmaScalePair {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (r : ℤ) :
    Real.sqrt ((aux_sigmaScalePair γ ι i 0 r) ^ 2 +
      (aux_sigmaScalePair γ ι i 1 r) ^ 2) = aux_sigmaScale γ ι i r := by sorry
