-- Prove2me | Theorems.hex_0d.hex_78.Thm_OAI_DefocusingNLS_radialMatchedWeak_chain_physical_extension
-- name    : OAI.DefocusingNLS.radialMatchedWeak_chain_physical_extension
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T06:40:11.949754+00:00
-- url     : https://prove2.me/theorems/0d780486-0a18-591f-9b4b-050b267a3579
-- title:
--   OAI.DefocusingNLS.radialMatchedWeak_chain_physical_extension: intermediate lemma from OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.DefocusingNLS.radialMatchedWeak_chain_physical_extension` of [lean/OAI/MathematicalPhysics/DefocusingNLS/Profile/RadialMatchedWeakChainPhysical.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Profile/RadialMatchedWeakChainPhysical.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.DefocusingNLS`, with `open Set Filter`, `open ProfileCertificate`):
--
--   ```lean
--   theorem radialMatchedWeak_chain_physical_extension (ell : ℕ) (z : ProfileMatchingBall)
--       (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
--       (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
--       (hLR : radialShootingR (profileMatchingParameter z) < R)
--       (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
--       (ζ : ℂ) (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u₀ u₁ : SpectralHarmonicPair ell R)
--       (hu₀ : u₀ ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
--       (hu₁ : u₁ ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
--       (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
--       (hB : B = spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
--         (radialMatchedFreeTransportFunction z R)
--         (spectralGaugeRobin (radialShootingFreeExterior z R) (deriv (radialShootingFreeExterior z) R) M))
--       (hB' : B' = spectralFluxBoundarySlope R (radialMatchedFreeMassFunction z R)
--         (spectralGaugeRobinSlope (radialShootingFreeExterior z R) M'))
--       (he₀ : let hR := (radialMatchedCore_radius_pos z).trans hLR
--         ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
--           spectralHarmonicPairComplexForm ell R w u₀ v =
--             inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
--               (spectralHarmonicObservation ell R hR u₀)) v)
--       (he₁ : let hR := (radialMatchedCore_radius_pos z).trans hLR
--         ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
--           spectralHarmonicPairComplexForm ell R w u₁ v =
--             inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
--               (spectralHarmonicObservation ell R hR u₁) +
--               spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B'
--                 (spectralHarmonicObservation ell R hR u₀)) v) :
--       let L := radialShootingR (profileMatchingParameter z)
--       let hR := (radialMatchedCore_radius_pos z).trans hLR
--       let Q := radialShootingFreeExterior z
--       let X₀ := spectralPhysicalGaugePair Q (spectralHarmonicRepresentative ell R hR u₀.fst)
--         (spectralHarmonicRepresentative ell R hR u₀.snd)
--       ∃ X : ℝ → ((ℂ × ℂ) × (ℂ × ℂ)), ContinuousOn X (Icc L R) ∧
--         EqOn X (spectralPhysicalGaugePair Q (spectralHarmonicRepresentative ell R hR u₁.fst)
--           (spectralHarmonicRepresentative ell R hR u₁.snd)) (Ioo L R) ∧
--         spectralFreeCoreBoundary ell L (X L)=0 ∧
--         (∀ r ∈ Ioo L R, HasDerivAt X
--           (spectralFreePhysicalPairField (radialShootingB (profileMatchingParameter z)) ζ
--             ((ell : ℂ)*((ell : ℂ)+10)) r (X r)+spectralFreeChainSource (X₀ r)) r) ∧
--         spectralPhysicalDerivativeMap (X R) = M (spectralPhysicalValueMap (X R)) +
--           M' (spectralGaugeColumns (Q R) (spectralHarmonicPairTraces ell R hR u₀))
--   ```
--
--   **Definitions.** The statement is written with `OAI.DefocusingNLS.SpectralAngularL2`, `OAI.DefocusingNLS.SpectralHarmonicEnergy`, `OAI.DefocusingNLS.SpectralHarmonicJet`, `OAI.DefocusingNLS.SpectralHarmonicPair`, `OAI.DefocusingNLS.SpectralRadialJetSpace`, `OAI.DefocusingNLS.SpectralRadialL2`, `OAI.DefocusingNLS.SpectralRadialObservationSpace`, `OAI.DefocusingNLS.radialPressureMeasure`, `OAI.DefocusingNLS.radialShootingB`, `OAI.DefocusingNLS.radialShootingR`, `OAI.DefocusingNLS.spectralAngularMeasure`, `OAI.DefocusingNLS.spectralHarmonicObservation`, `OAI.DefocusingNLS.ProfileCertificate.ProfileMatchingBall`, `OAI.DefocusingNLS.ProfileCertificate.diskProfile` and `OAI.DefocusingNLS.ProfileCertificate.profileMatchingParameter` (definitions bundle `OAIQ533NLSB001` of this split); `OAI.DefocusingNLS.spectralFluxBoundary`, `OAI.DefocusingNLS.spectralFluxBoundarySlope`, `OAI.DefocusingNLS.spectralFreeChainSource`, `OAI.DefocusingNLS.spectralFreeCoreBoundary`, `OAI.DefocusingNLS.spectralFreePhysicalPairField`, `OAI.DefocusingNLS.spectralGaugeColumns`, `OAI.DefocusingNLS.spectralGaugeRobin`, `OAI.DefocusingNLS.spectralGaugeRobinSlope`, `OAI.DefocusingNLS.spectralPhysicalDerivativeMap`, `OAI.DefocusingNLS.spectralPhysicalGaugePair` and `OAI.DefocusingNLS.spectralPhysicalValueMap` (definitions bundle `OAIQ533NLSB002` of this split); `OAI.DefocusingNLS.SpectralHarmonicWeight` (definitions bundle `OAIQ533NLSB004` of this split); `OAI.DefocusingNLS.radialMatchedFreeMassFunction`, `OAI.DefocusingNLS.radialMatchedFreeTransportFunction`, `OAI.DefocusingNLS.radialShootingFreeExterior`, `OAI.DefocusingNLS.spectralHarmonicCoreSubspace` and `OAI.DefocusingNLS.spectralHarmonicRepresentative` (definitions bundle `OAIQ533NLSB005` of this split); `OAI.DefocusingNLS.spectralHarmonicPairTraces` and `OAI.DefocusingNLS.spectralRadialWeightMultiplier` (definitions bundle `OAIQ533NLSB007` of this split); `OAI.DefocusingNLS.spectralHarmonicPairComplexForm` (definitions bundle `OAIQ533NLSB008` of this split); `OAI.DefocusingNLS.radialMatchedCore_radius_pos`, `OAI.DefocusingNLS.radialMatchedLimitWeakOperator` and `OAI.DefocusingNLS.spectralLowerOrderSlope` (definitions bundle `OAIQ533NLSB010` of this split).
--
--   **Used by.** The proofs of `OAI.DefocusingNLS.radialMatchedCanonicalPencil_eventually_simple` and `OAI.DefocusingNLS.radialMatchedCanonicalPencil_no_splitting` of this split import it.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Profile/RadialMatchedWeakChainPhysical.lean (declaration OAI.DefocusingNLS.radialMatchedWeak_chain_physical_extension)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010

section

attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_chain_physical_extension (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u₀ u₁ : SpectralHarmonicPair ell R)
    (hu₀ : u₀ ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (hu₁ : u₁ ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hB : B = spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
      (radialMatchedFreeTransportFunction z R)
      (spectralGaugeRobin (radialShootingFreeExterior z R) (deriv (radialShootingFreeExterior z) R) M))
    (hB' : B' = spectralFluxBoundarySlope R (radialMatchedFreeMassFunction z R)
      (spectralGaugeRobinSlope (radialShootingFreeExterior z R) M'))
    (he₀ : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u₀ v =
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u₀)) v)
    (he₁ : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u₁ v =
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u₁) +
            spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B'
              (spectralHarmonicObservation ell R hR u₀)) v) :
    let L := radialShootingR (profileMatchingParameter z)
    let hR := (radialMatchedCore_radius_pos z).trans hLR
    let Q := radialShootingFreeExterior z
    let X₀ := spectralPhysicalGaugePair Q (spectralHarmonicRepresentative ell R hR u₀.fst)
      (spectralHarmonicRepresentative ell R hR u₀.snd)
    ∃ X : ℝ → ((ℂ × ℂ) × (ℂ × ℂ)), ContinuousOn X (Icc L R) ∧
      EqOn X (spectralPhysicalGaugePair Q (spectralHarmonicRepresentative ell R hR u₁.fst)
        (spectralHarmonicRepresentative ell R hR u₁.snd)) (Ioo L R) ∧
      spectralFreeCoreBoundary ell L (X L)=0 ∧
      (∀ r ∈ Ioo L R, HasDerivAt X
        (spectralFreePhysicalPairField (radialShootingB (profileMatchingParameter z)) ζ
          ((ell : ℂ)*((ell : ℂ)+10)) r (X r)+spectralFreeChainSource (X₀ r)) r) ∧
      spectralPhysicalDerivativeMap (X R) = M (spectralPhysicalValueMap (X R)) +
        M' (spectralGaugeColumns (Q R) (spectralHarmonicPairTraces ell R hR u₀)) := by
  sorry

end DefocusingNLS

end OAI
end
