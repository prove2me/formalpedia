-- Prove2me | Theorems.hex_2a.hex_ea.Thm_Auto_aux_fourier_setIntegral_swap
-- name    : Auto.aux_fourier_setIntegral_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:17.151342+00:00
-- url     : https://prove2.me/theorems/2aea1ce8-a12e-5959-9f0e-57c918986cb2
-- title:
--   Auto: aux fourier set Integral swap
-- statement:
--   Fubini interchange for the compact scale integral in the Fourier-support
--   calculation of `integralFct` (Lemma `Auto.integralFct`).
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1370-L1381
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1370-L1381

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_fourier_setIntegral_swap
    {V} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (k : ℝ → V → ℂ) (a b : ℝ) (xi : V)
    (h : Integrable (fun q : ℝ × V =>
      Complex.exp (↑(-2 * Real.pi * ⟪q.2, xi⟫) * Complex.I) • k q.1 q.2)
      ((volume.restrict (Set.Icc a b)).prod volume)) :
    FourierTransform.fourier (fun u : V => ∫ t in Set.Icc a b, k t u) xi =
      ∫ t in Set.Icc a b, FourierTransform.fourier (k t) xi := by sorry
