-- Prove2me | Theorems.hex_07.hex_f0.Thm_Zeta23_thmA_cumulative_of_traces
-- name    : Zeta23.thmA_cumulative_of_traces
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-17T21:57:32.943351+00:00
-- url     : https://prove2.me/theorems/07f076b8-361b-4571-8ff3-d50d2c592dea
-- title:
--   Cumulative Theorem A modulo the thm:traces hypothesis
-- statement:
--   Here $N(0, T)$ (`Ncount 0 T`) counts the nontrivial zeros $\rho$ of Mathlib's `riemannZeta` ($\zeta(\rho) = 0$, $0 < \operatorname{Re}\rho < 1$) with $0 < \operatorname{Im}\rho \le T$, with multiplicity, and $N_0^*(0, T)$ (`N0star 0 T`) counts the distinct such zeros on the critical line $\operatorname{Re}\rho = 1/2$ (each counted once). The hypotheses are: the paper's input package `PaperInputs` for the $\zeta$ zero configuration; a taper profile $\varrho$ (`TaperProfile`); and the thm:traces hypothesis `ThmTracesHyp (paramsOf ϱ lam) zetaZeroConfig` — the trace asymptotics [eq:tr1], [eq:tr2], [eq:ratio] for the mollified matrix $\tilde G$ — for every exponent $\lambda \in [1/2, 1)$.
--
--   The conclusion is the cumulative $\varepsilon$-form of Theorem A (equivalently $\liminf_{T \to \infty} N_0^*(T)/N(T) \ge 2/3$): for every $\varepsilon > 0$ there is $T_0$ such that for all $T \ge T_0$,
--   $$\Big(\frac{2}{3} - \varepsilon\Big)\, N(0, T) \;\le\; N_0^*(0, T).$$
--
--   In `Zeta23.Main`, this combines the dyadic form `thmA_of_traces` with the dyadic-summation wrapper `cumulative_of_dyadic` (using Riemann–von Mangoldt from the input package). It is consumed by `Zeta23.thmA3_cumulative`, where the traces hypothesis is discharged by the proved `PrimeSide.thm_traces`.
-- source:
--   https://github.com/anthropics/zeta-23-lean/blob/182afbf851aa42a8ae78507be83f2356d3a33260/Zeta23/Main.lean#L194-L199

import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_51.hex_37.Def_Zeta23_Assembly
import Definitions.hex_37.hex_be.Def_Zeta23_Assembly_Inputs
import Definitions.hex_b7.hex_aa.Def_Zeta23_Defs
import Definitions.hex_11.hex_a3.Def_Zeta23_Defs_Profile
import Definitions.hex_72.hex_c0.Def_Zeta23_ExplicitFormula
import Definitions.hex_e6.hex_1b.Def_Zeta23_FromPNTPlus_EulerMaclaurin
import Definitions.hex_a9.hex_e6.Def_Zeta23_FromPNTPlus_Mertens
import Definitions.hex_4b.hex_a4.Def_Zeta23_Hypotheses
import Definitions.hex_bb.hex_1d.Def_Zeta23_LinAlg_HermitianPosPart
import Definitions.hex_09.hex_c4.Def_Zeta23_LinAlg_PosIndex
import Definitions.hex_5c.hex_b9.Def_Zeta23_LinAlg_Sylvester
import Definitions.hex_35.hex_b9.Def_Zeta23_LinAlg_VonNeumann
import Definitions.hex_7f.hex_dc.Def_Zeta23_Main
import Definitions.hex_ad.hex_fd.Def_Zeta23_Poisson
import Definitions.hex_04.hex_99.Def_Zeta23_PrimeSideTemp
import Definitions.hex_b6.hex_f1.Def_Zeta23_Statement
import Definitions.hex_2d.hex_4d.Def_Zeta23_Statement_Seam
import Definitions.hex_5f.hex_0c.Def_Zeta23_Statement_SeamClosed
import Definitions.hex_60.hex_46.Def_Zeta23_Tail
import Definitions.hex_f5.hex_fa.Def_Zeta23_Tail_Basic
import Definitions.hex_9b.hex_07.Def_Zeta23_Tail_RankOne
import Definitions.hex_89.hex_aa.Def_Zeta23_Taper_Basic
import Definitions.hex_2f.hex_63.Def_Zeta23_Taper_Params
import Definitions.hex_ab.hex_93.Def_Zeta23_TracesBoundsE
import Definitions.hex_f3.hex_bf.Def_Zeta23_ZeroSide
import Definitions.hex_33.hex_78.Def_Zeta23_ZetaReflect

open Filter Topology
open Zeta23
open Assembly

theorem Zeta23.thmA_cumulative_of_traces (H : PaperInputs zetaZeroConfig) {ϱ : ℝ → ℝ}
    (hϱ : TaperProfile ϱ)
    (hTr : ∀ lam : ℝ, 1 / 2 ≤ lam → lam < 1 → ThmTracesHyp (paramsOf ϱ lam) zetaZeroConfig) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 / 3 - ε) * (Ncount 0 T : ℝ) ≤ N0star 0 T := by sorry
