-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianPartialTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:31:22.969352+00:00
-- url     : https://prove2.me/submissions/133b774d-c334-4439-90d9-840ed996144f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_cb.hex_e4.Thm_Auto_aux_inductPositiveTerms_gaussianBase_nonneg
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (hc : 0 ≤ c) (N : ℕ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    0 ≤ gaussianPartialTerm γ i ι w c N j x := by
  unfold gaussianPartialTerm
  apply mul_nonneg
  · apply mul_nonneg
    · exact mul_nonneg hc (Real.rpow_nonneg (by norm_num) _)
    · exact aux_gaussianDominationWeight_nonneg _
  · apply Finset.sum_nonneg
    intro b hb
    exact gaussianBase_nonneg γ i ι w b hb _ j x
end Auto.aux_inductPositiveTerms
