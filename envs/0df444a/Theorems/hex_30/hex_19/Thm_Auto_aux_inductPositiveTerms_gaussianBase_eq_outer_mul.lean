-- Prove2me | Theorems.hex_30.hex_19.Thm_Auto_aux_inductPositiveTerms_gaussianBase_eq_outer_mul
-- name    : Auto.aux_inductPositiveTerms.gaussianBase_eq_outer_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:52.715295+00:00
-- url     : https://prove2.me/theorems/30197306-6e20-5891-9acc-9d1c43c32219
-- title:
--   aux induct Positive Terms: gaussian Base eq outer mul
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Base eq outer mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1264-L1274
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1264-L1274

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
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.gaussianBase_eq_outer_mul {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (m : Fin 2 → ℕ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    gaussianBase γ i ι w b m j x =
      outerGaussianProduct γ i j x *
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) := by sorry
