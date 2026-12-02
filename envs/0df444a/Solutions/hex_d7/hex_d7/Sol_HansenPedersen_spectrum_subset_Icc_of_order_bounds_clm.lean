-- Prove2me | solution 1 for HansenPedersen.spectrum_subset_Icc_of_order_bounds_clm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:51.138175+00:00
-- url     : https://prove2.me/submissions/2ef5b263-1011-4d12-8186-54522d4fed38

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core

set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
namespace HansenPedersen
theorem _root_.solution
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (K →L[ℂ] K) IsSelfAdjoint]
    [Nontrivial (K →L[ℂ] K)]
    {T : K →L[ℂ] K} {α β : ℝ} (hT : IsSelfAdjoint T)
    (hlow : (α : ℂ) • (1 : K →L[ℂ] K) ≤ T)
    (hupp : T ≤ (β : ℂ) • (1 : K →L[ℂ] K)) :
    spectrum ℝ T ⊆ Set.Icc α β := by
  intro x hx
  constructor
  · exact (algebraMap_le_iff_le_spectrum (R := ℝ) (A := K →L[ℂ] K) (p := IsSelfAdjoint)
      (r := α) (a := T) (ha := hT)).1 hlow x hx
  · exact (le_algebraMap_iff_spectrum_le (R := ℝ) (A := K →L[ℂ] K) (p := IsSelfAdjoint)
      (r := β) (a := T) (ha := hT)).1 hupp x hx
end HansenPedersen
