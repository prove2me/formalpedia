-- Prove2me | Theorems.hex_23.hex_27.Thm_Auto_aux_inductPositiveTerms_gaussianPartialTerm_tensorSquareExtension_eq_sum
-- name    : Auto.aux_inductPositiveTerms.gaussianPartialTerm_tensorSquareExtension_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:41:20.017571+00:00
-- url     : https://prove2.me/theorems/23277dc3-c6fa-5a56-bff6-472af95c49fd
-- title:
--   aux induct Positive Terms: gaussian Partial Term tensor Square Extension eq sum
-- statement:
--   The aux induct Positive Terms construction uses the gaussian Partial Term tensor Square Extension eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1498-L1525
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1498-L1525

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

theorem Auto.aux_inductPositiveTerms.gaussianPartialTerm_tensorSquareExtension_eq_sum {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (N : ℕ) (j : ℤ) :
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (gaussianPartialTerm γ i ι w c N j) (sigmaMultiplier γ ι i j) =
    fun y => ∑ b : {b // b ∈ w.B},
      (c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
        aux_gaussianDominationWeight (finTwoNatEnum N)) *
      tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
        (gaussianBase γ i ι w b.1 (finTwoNatEnum N) j)
        (sigmaMultiplier γ ι i j) y := by sorry
