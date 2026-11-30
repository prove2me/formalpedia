-- Prove2me | Theorems.hex_16.hex_5a.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_eq_outer
-- name    : Auto.aux_inductPositiveTerms.gaussianPartialTerm_eq_outer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:22:36.485193+00:00
-- url     : https://prove2.me/theorems/165a7535-8da1-4c25-90ca-978e53d6ae96
-- title:
--   aux induct Positive Terms: gaussian Partial Term eq outer
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Partial Term eq outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1374-L1388
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1374-L1388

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

theorem Auto.aux_inductPositiveTerms.gaussianPartialTerm_eq_outer {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (N : ℕ) (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
    gaussianPartialTerm γ i ι w c N j x =
      c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
        outerGaussianProduct γ i j x *
        (aux_gaussianDominationWeight (finTwoNatEnum N) *
          ∑ b ∈ w.B,
            aux_dominatingGaussianTerm (w.scales b (finTwoNatEnum N))
              (w.orientation b) j (x.1 i, x.2 i)) := by sorry
