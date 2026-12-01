-- Prove2me | Theorems.hex_2c.hex_ac.Thm_OAI_HarmonicCounterexample_LinearODE_compact_inserted_linear_C1
-- name    : OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T01:55:00.449125+00:00
-- url     : https://prove2.me/theorems/2cac99a3-e93f-508f-a095-acc819197442
-- title:
--   OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1: intermediate lemma from OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1` of [lean/OAI/Geometry/HarmonicGrowth/EndpointBounds.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/EndpointBounds.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.HarmonicCounterexample.LinearODE`, with `open Set HarmonicCounterexample.FiniteControl.SmoothWord`, `open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius`):
--
--   ```lean
--   theorem compact_inserted_linear_C1 (basis : OrthonormalBasis ι ℝ E)
--       (hbasis : OrthonormalBasis κ ℝ H) {K : Set H} (hK : IsCompact K)
--       (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
--       (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
--       (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
--       (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 < θ) (hγ : 0 < γ)
--       (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
--       (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
--       (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
--       (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
--       ∃ T₀ ρ C : ℝ,1 ≤ T₀ ∧ 0 < ρ ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
--         ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ)
--           (S : Set H), IsOpen S → IsPreconnected S → S ⊆ K →
--         ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
--         (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
--         (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
--         (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
--         0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
--         0 ≤ a → 0 ≤ δ → 0 ≤ ε →
--         (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
--         (∀ t ∈ Icc a (a+T),γ ≤ b t) →
--         δ+T⁻¹+ε ≤ ρ →
--         ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
--         let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
--         let v := fun t => scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (max 0 (t-a))
--         let W := fun x => flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
--           (unitPacketCoefficient (fun j => amps j x) (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) t)) 1 1
--         let Y := fun x => Real.exp (-(∫ t in a..a+T,v t)) •
--           (operatorValue (A x) b l (a+T)*Ring.inverse (operatorValue (A x) b l a))
--         let Q := fun x => orthogonalMatrix basis (slope (A x) b l (a+T))-θ • (1:Matrix ι ι ℝ)
--         ∀ x ∈ S,DifferentiableAt ℝ Y x ∧ DifferentiableAt ℝ Q x ∧
--           max (max ‖Y x-W x‖ ‖fderiv ℝ Y x-fderiv ℝ W x‖)
--             (max ‖Q x‖ ‖fderiv ℝ Q x‖) ≤ C*(δ+T⁻¹+ε)
--   ```
--
--   **Definitions.** The statement is written with `OAI.HarmonicCounterexample.LinearODE.bergerSlowGenerator`, `OAI.HarmonicCounterexample.LinearODE.flow`, `OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_8`, `OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_26`, `OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_26`, `OAI.HarmonicCounterexample.LinearODE.operatorValue`, `OAI.HarmonicCounterexample.LinearODE.orthogonalMatrix`, `OAI.HarmonicCounterexample.LinearODE.scalarBaseline`, `OAI.HarmonicCounterexample.LinearODE.slope`, `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.insertWord` and `OAI.HarmonicCounterexample.FiniteControl.SmoothWord.unitPacketCoefficient` (definitions bundle `OAIQ534HG008` of this split).
--
--   **Used by.** The proofs of `OAI.HarmonicCounterexample.LinearODE.global_actual_transmission` and `OAI_HarmonicCounterexample_LinearODE_local_physical_tuning` of this split import it.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 361; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/EndpointBounds.lean (declaration OAI.HarmonicCounterexample.LinearODE.compact_inserted_linear_C1)

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_78.hex_9a.Def_OAIQ534HG008

section

attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.monomialIndexFintype _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace HarmonicCounterexample.LinearODE
open Set HarmonicCounterexample.FiniteControl.SmoothWord
open scoped ContDiff InnerProductSpace BigOperators Matrix.Norms.Frobenius
variable {E H ι κ : Type*} {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealId_solutions_26
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedSpaceRealContinuousLinearMapId_solutions_26
local instance instNormedAddCommGroupProdContinuousLinearMapRealId_solutions_23_r5a9b45_1 : NormedAddCommGroup ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealProdContinuousLinearMapId_solutions_23_r5a9b45_1 : NormedSpace ℝ ((E →L[ℝ] E)×(E →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdProd_solutions_23_r5a9b45_1 : NormedAddCommGroup (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdProd_solutions_23_r5a9b45_1 : NormedSpace ℝ (((E →L[ℝ] E)×(E →L[ℝ] E)) →L[ℝ] ((E →L[ℝ] E)×(E →L[ℝ] E))) := ContinuousLinearMap.toNormedSpace
attribute [local instance] OAI.HarmonicCounterexample.LinearODE.instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_8
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_8_r5a9b45_1 : NormedSpace ℝ (H →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNormedAddCommGroupContinuousLinearMapRealIdMatrix_solutions_9_r5a9b45_1 : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceRealContinuousLinearMapIdMatrix_solutions_9_r5a9b45_1 : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ) := ContinuousLinearMap.toNormedSpace
theorem compact_inserted_linear_C1 (basis : OrthonormalBasis ι ℝ E)
    (hbasis : OrthonormalBasis κ ℝ H) {K : Set H} (hK : IsCompact K)
    (r B β p₀ θ γ M : ℝ) (D : Fin n → E →L[ℝ] E)
    (hD : ∀ j v,inner ℝ v (D j v) ≤ 0)
    (hBD : ∀ j v,-(B*‖v‖^2) ≤ inner ℝ v (D j v))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hθ : 0 < θ) (hγ : 0 < γ)
    (hden : p₀+2*θ ≠ 0) (hroot : β*B-p₀*θ-θ^2=0)
    (amps : Fin n → H → ℝ) (amps' : Fin n → H → H →L[ℝ] ℝ)
    (ha : ∀ x ∈ K,∀ j,HasFDerivAt (amps j) (amps' j x) x)
    (hc : ∀ j,ContinuousOn (amps j) K) (hd : ∀ j,ContinuousOn (amps' j) K) :
    ∃ T₀ ρ C : ℝ,1 ≤ T₀ ∧ 0 < ρ ∧ 1 ≤ C ∧ ∀ T ≥ T₀,
      ∀ (history : ℝ → E →L[ℝ] E) (α b : ℝ → ℝ) (MH Mb l B₀ a δ ε : ℝ)
        (S : Set H), IsOpen S → IsPreconnected S → S ⊆ K →
      ContDiff ℝ ∞ history → ContDiff ℝ ∞ α → Continuous b → 0 ≤ MH → 0 ≤ Mb →
      (∀ t,|α t| ≤ M) → (∀ t,0 ≤ α t) → (∀ t,|b t| ≤ Mb) →
      (∀ t,‖history t‖ ≤ MH) → (∀ t v,0 ≤ inner ℝ v (history t v)) →
      (∀ t ∈ Icc a (a+T),history t=α t • (B • (1:E →L[ℝ] E))) →
      0 < l → (∀ t ≤ 0,∀ v,history t v=(l*(l+B₀)) • v) → (∀ t ≤ 0,b t=B₀) →
      0 ≤ a → 0 ≤ δ → 0 ≤ ε →
      (∀ t ∈ Icc a (a+T),|α t-β| ≤ δ) → (∀ t ∈ Icc a (a+T),|b t-p₀| ≤ δ) →
      (∀ t ∈ Icc a (a+T),γ ≤ b t) →
      δ+T⁻¹+ε ≤ ρ →
      ‖orthogonalMatrix basis (slope history b l a)-θ • (1:Matrix ι ι ℝ)‖ ≤ ε →
      let A := fun x => insertWord history α r (B • (1:E →L[ℝ] E)) D (fun j => amps j x) a T
      let v := fun t => scalarBaseline (fun s => α (a+s)*B) (fun s => b (a+s)) θ (max 0 (t-a))
      let W := fun x => flow (fun t => ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
        (unitPacketCoefficient (fun j => amps j x) (fun j => bergerSlowGenerator r B β p₀ θ 1 (D j)) t)) 1 1
      let Y := fun x => Real.exp (-(∫ t in a..a+T,v t)) •
        (operatorValue (A x) b l (a+T)*Ring.inverse (operatorValue (A x) b l a))
      let Q := fun x => orthogonalMatrix basis (slope (A x) b l (a+T))-θ • (1:Matrix ι ι ℝ)
      ∀ x ∈ S,DifferentiableAt ℝ Y x ∧ DifferentiableAt ℝ Q x ∧
        max (max ‖Y x-W x‖ ‖fderiv ℝ Y x-fderiv ℝ W x‖)
          (max ‖Q x‖ ‖fderiv ℝ Q x‖) ≤ C*(δ+T⁻¹+ε) := by
  sorry

end HarmonicCounterexample.LinearODE

end

end OAI
end
