-- Prove2me | Theorems.hex_41.hex_3b.Thm_P2M_pp__deriv_eq_cd11c1fa4d26
-- name    : P2M_pp__deriv_eq_cd11c1fa4d26
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:49:45.359623+00:00
-- url     : https://prove2.me/theorems/413b6cee-12c6-4400-a3d0-7c65abd60d0f
-- title:
--   P2 M pp  deriv eq cd11c1fa4d26: P2 M pp  deriv eq cd11c1fa4d26
-- statement:
--   The P2 M pp  deriv eq cd11c1fa4d26 construction uses the P2 M pp  deriv eq cd11c1fa4d26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/upstream-config/patches/PrimeNumberTheoremAnd-lean4341.patch#L1010-L1011
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/upstream-config/patches/PrimeNumberTheoremAnd-lean4341.patch#L1010-L1011

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.MulChar.Lemmas
import Definitions.hex_b5.hex_ae.Def_PrimeNumberTheoremAnd_Fourier
import Definitions.hex_41.hex_ac.Def_PrimeNumberTheoremAnd_SmoothExistence
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Definitions.hex_8a.hex_3f.Def_PrimeNumberTheoremAnd_Wiener
set_option autoImplicit true
open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate
variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]
attribute [fun_prop] Real.continuous_fourierChar
attribute [fun_prop] measurable_coe_nnreal_ennreal

theorem P2M_pp__deriv_eq_cd11c1fa4d26 (a : ℝ) : deriv (pp' a) = fun _ => a ^ 2 * 2 := by sorry

alias «pp'_deriv_eq» := P2M_pp__deriv_eq_cd11c1fa4d26
