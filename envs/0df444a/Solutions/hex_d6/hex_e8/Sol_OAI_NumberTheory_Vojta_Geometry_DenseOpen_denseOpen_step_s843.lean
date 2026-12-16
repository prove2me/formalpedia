-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Geometry.DenseOpen.denseOpen_step_s843
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T00:07:15.584415+00:00
-- url     : https://prove2.me/submissions/082ce952-46f0-4055-8e1f-bfa836a732bf

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_df.hex_9e.Def_OAIQ843VT019

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Log_Assoc
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Associated log structure

`P.assoc` is initial among maps from `P` to log structures (also for maps
over varying rings). We give the explicit equation criterion
`assoc_eq` as well as a pushout elimination principle.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Function

variable {A B : Type*} [CommRing A] [CommRing B]
variable (P : Prelog A)
variable {N : Type*} [CommMonoid N]

section

variable {P} {Q : Prelog B} {f : A →+* B}

/-! ## Strict maps -/

namespace Hom

variable {C : Type*} [CommRing C] {R : Prelog C} {g : B →+* C}

namespace IsStrict

variable {φ : P.Hom Q f}

lemma surj (h : φ.IsStrict) (hq : Q.IsLog) (x : Q.M) :
    ∃ m u, x = φ.map m * hq.unit u := by
  obtain ⟨m,u,e⟩ := h.assoc_surj (Q.toAssoc.map x)
  refine ⟨m,u,hq.bijective_toAssoc.1 ?_⟩
  rw [map_mul, map_unit _ _ Q.assoc_isLog]
  exact e

end IsStrict

end Hom

end

end OAI.NumberTheory.Transcendence.Prelog
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_Frob_Free
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAddCommGroupOmega _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraCarrierCdga _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.Diff.instModuleOmega _root_.OAI.NumberTheory.Transcendence.Diff.instModulePieceCdga _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charts by free monoids

For a pre-log structure, we say given log elements form a free chart
if they present the logification (the map from the free pre-log monoid is strict).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Prelog

open Multiplicative

universe u v

variable {ι : Type v}

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B]

variable {P : Prelog A} {Q : Prelog B}
variable {z : ι → A} {f : A →+* B}

namespace IsFreeChart

variable {x : ι → P.M} (h : P.IsFreeChart x)

include h

lemma surj (hp : P.IsLog) (m : P.M) :
    ∃ k u, m = FreeM.lift x k * hp.unit u :=
  h.strict.surj hp m

end IsFreeChart

end OAI.NumberTheory.Transcendence.Prelog
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Scheme.Hom

variable {x : X}

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Chart.postcomp (hf : f.Chart x z) (hg : g.EtaleAt (f x)) :
    (f ≫ g).Chart x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩

lemma Chart.of_postcomp (h : (f ≫ g).Chart x z) (hg : g.EtaleAt (f x)) :
    f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace Sp

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
open MvPolynomial

lemma etale_map_iff : Etale (map f) ↔ f.Etale :=
  HasRingHomProperty.Spec_iff (P := @Etale)

private lemma etale_map_eval₂ [Finite n] (z : n → A)
    (h : ∀ x, (map f).Chart x (fun i ↦ raw (z i) x)) :
    (eval₂Hom f z).Etale := by
  rw [← etale_map_iff, Scheme.Hom.etale_iff_forall_etaleAt]
  intro x
  refine Scheme.Hom.Chart.etaleAt_of_comp ?_ (chart_mvPolynomial _)
  rw [← map_comp, eval₂Hom_comp_C]
  convert h x using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  change (map (eval₂Hom f z)).rawMap (raw (MvPolynomial.X i)) x = _
  simp [AffineSpace.sp_rawMap]

lemma _root_.RingHom.Etale.formallyEtale {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (h : f.Etale) : f.FormallyEtale := by
  let := f.toAlgebra
  have : Algebra.Etale R S := h
  exact inferInstanceAs (Algebra.FormallyEtale R S)

variable {ι : Type*} [Finite ι]

lemma forall_chart_map_iff (z : ι → A) :
    (∀ x, (map f).Chart x (fun i ↦ raw (z i) x)) ↔
      f.FinitePresentation ∧ f.FormalChart z := by
  refine ⟨fun h ↦ ⟨(fp_map_iff _).mp (Scheme.Hom.fp_iff_forall_fpAt.mpr (fun x ↦
    (h x).fpAt)), ?_⟩, fun ⟨p, c⟩ ↦ chart_map p c⟩
  let e := equivShrink.{u} ι
  have := Finite.of_injective _ e.symm.injective
  have h' : f.FormalChart (z ∘ e.symm) :=
    (etale_map_eval₂ f _ (fun x ↦ (h x).reindex e.symm)).formallyEtale
  simpa [Function.comp_def] using h'.reindex e

end Sp

namespace Scheme.Hom

variable {ι : Type*} {V : X.Opens} {U : S.Opens}

variable (f : X ⟶ S)

lemma chart_fromSpec_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → Γ(X, V))
    (x : Spec Γ(X, V)) (hx : hV.fromSpec x ∈ V) :
    f.Chart (hV.fromSpec x) (fun i ↦ X.germOs V _ hx (z i)) ↔
      (Sp.map (f.appLE U V e).hom).Chart x (fun i ↦ Sp.raw (z i) x) := by
  rw [chart_iff_open hV.fromSpec, ← hU.SpecMap_appLE_fromSpec f hV e]
  simp only [Function.comp_def, fromSpec_mapOs]
  exact ⟨fun h ↦ h.of_postcomp (etaleAt ..), fun h ↦ h.postcomp (etaleAt ..)⟩

lemma forall_chart_iff_affine [Finite ι] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → Γ(X, V)) :
    (∀ x (hx : x ∈ V), f.Chart x (fun i ↦ X.germOs V x hx (z i))) ↔
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalChart z := by
  rw [← Sp.forall_chart_map_iff]
  constructor
  · intro h x
    have hx := hV.range_fromSpec.le (Set.mem_range_self x)
    exact (f.chart_fromSpec_iff hU hV e z x hx).mp (h _ hx)
  · intro h x hx
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hx
    exact (f.chart_fromSpec_iff hU hV e z y hx).mpr (h y)

lemma forall_chart_iff_affine_raw [Finite ι] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → X.Raw) (hz : ∀ i, X.RegOn V (z i)) :
    (∀ x ∈ V, f.Chart x (fun i ↦ z i x)) ↔
      (f.appLE U V e).hom.FinitePresentation ∧
        (f.appLE U V e).hom.FormalChart (fun i ↦ (hz i).sectionOf) := by
  rw [← forall_chart_iff_affine _ hU hV]
  simp only [RegOn.germOs_sectionOf]

variable {f} in
lemma Chart.exists_affine [Finite ι] {x : X} {z : ι → X.Os x} (h : f.Chart x z)
    (hU : IsAffineOpen U) (hfx : f x ∈ U) {W : X.Opens} (hx : x ∈ W) :
    ∃ (V : X.Opens) (hxV : x ∈ V) (e : V ≤ f ⁻¹ᵁ U) (t : ι → Γ(X, V)),
      V ≤ W ∧ IsAffineOpen V ∧
      (∀ i, X.germOs V x hxV (t i) = z i) ∧
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalChart t := by
  choose s hs es using fun i ↦ X.exists_regAt (z i)
  rw [← funext es] at h
  obtain ⟨T, hxT, hT, hsT⟩ := exists_open_reg (h.eventually s hs) hs
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ T ⊓ f ⁻¹ᵁ U from ⟨⟨hx, hxT⟩, hfx⟩)
  have hsV (i) : X.RegOn V (s i) := (hsT i).mono (fun _ hy ↦ (leV hy).1.2)
  exact ⟨V, hxV, leV.trans inf_le_right, fun i ↦ (hsV i).sectionOf,
    leV.trans (inf_le_left.trans inf_le_left), hV,
    (fun i ↦ by rw [RegOn.germOs_sectionOf, es]),
    (f.forall_chart_iff_affine_raw hU hV _ s hsV).mp (fun y hy ↦ hT y (leV hy).1.2)⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

-- `MvPolynomial.coeff` (exponent before the polynomial) is now in Mathlib.

theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p

end MvPolynomial
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field notation/API

`X.Fn` is mathlib's function field as a type. It is definitionally also the generic
stalk but given a distinct name for typeclass inference.

* `π.spFn` for a scheme over `Sp A` gives the hom `A →+* X.Fn`; induced algebra
  via `letI := π.spFn.toAlgebra`.
* `X.toFn x : X.Os x →+* X.Fn` generization.
* `X.ptFn : X.pt X.Fn` generic point.
-/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

lemma Hom.spOs_apply (π : X ⟶ Sp A) (x : X) (a : A) : π.spOs x a = π.spCoord a x := rfl

variable (X) [IsIntegral X]

variable {X}

namespace Hom

lemma pt_ptFn_sp (π : X ⟶ Sp A) : π.pt X.ptFn = Sp.pt π.spFn := π.pt_ptOs_sp _

@[reassoc]
lemma ptFn_comp_sp (π : X ⟶ Sp A) : X.ptFn.hom ≫ π = Sp.map π.spFn :=
  congrArg Scheme.pt.hom π.pt_ptFn_sp

open Scheme.pt

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_RationalSections
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational sections of line bundles

On an integral scheme `X`, with a line `L` in Transcendence's model (stalkwise
framing), rational sections are simply elements of `X.Fn` (taken in the
given framing at the generic point).

`L.coeff x` computes change of frame from the generic point to x.
-/

section
noncomputable section

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0}) [IsIntegral X]

lemma toFn_mem (x : X) (y : X.Os x) : X.toFn x y ∈ X.fnLocal x :=
  ⟨y, rfl⟩

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field lemmas for the geometric transfer step

## Subalgebras of a function field with étale coordinates

We need to work with finitely many charts, so although both the input SNC
coordinates and the output tensor condition can be given stalkwise, we pass via
charts persisting on an open neighborhood. This file supplies the requisite
formal étaleness and fraction field conditions on a small affine.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.ChartTransfer

open WittTransfer

section Affine

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Sp k) {U : X.Opens}

variable (U) [Nonempty U]

variable {U}

private lemma toFn_germ (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    X.toFn x (X.germOs U x hx s) = toFn U s :=
  X.algebraMap_germ_eq_germToFunctionField hx s

private lemma scalar_toFn (a : k) :
    toFn U (scalar π U a) = π.spFn a := by
  obtain ⟨x, hx⟩ := Classical.choice ‹Nonempty U›
  rw [← toFn_germ x hx, ← π.toFn_spOs x, Scheme.Hom.spOs_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
  erw [Scheme.Hom.mapOs_germOs]
  congr 1
  exact X.germOs_res (homOfLE (show U ≤ π ⁻¹ᵁ ⊤ from fun _ _ => trivial)) _ hx _

/-- Transport a formal chart to the actual range subalgebra in the fraction field. -/
private lemma chart_image {A K I : Type} [CommRing A] [Field K] [Algebra k K] [Algebra A K]
    [IsFractionRing A K] (c : k →+* A) (hc : ∀ a, algebraMap A K (c a) = algebraMap k K a)
    (z : I → A) (hz : c.FormalChart z) :
    ∃ (R : Subalgebra k K) (hm : ∀ i, algebraMap A K (z i) ∈ R),
      R.toSubring = (algebraMap A K).range ∧
      IsFractionRing R K ∧
      (algebraMap k R).FormalChart
        (fun i => (⟨algebraMap A K (z i), hm i⟩ : R)) := by
  let R : Subalgebra k K := {
    (algebraMap A K).range with
    algebraMap_mem' := fun a => ⟨_, hc a⟩ }
  let e : A ≃+* R := RingEquiv.ofBijective (algebraMap A K).rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective A K (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  refine ⟨R, fun i => ⟨_, rfl⟩, rfl, ?_, ?_⟩
  · apply IsFractionRing.of_ringEquiv_left e.symm
    intro x
    exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
  · have h : e.toRingHom.comp c = algebraMap k R :=
      RingHom.ext fun a => Subtype.ext (hc a)
    rw [← h]
    exact hz.postcomp (g := e.toRingHom) (.of_bijective e.bijective)

private lemma range_eventually {x : X} (s : Set X.Fn) (hs : s.Finite)
    (hsx : s ⊆ X.fnLocal x) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ (V : X.Opens) [Nonempty V],
      x ∈ V → V ≤ W → s ⊆ (toFn V).range := by
  have := hs.fintype
  have h (a : s) : ∃ t : X.Raw, X.RegAt x t ∧ X.toFn x (t x) = a := by
    obtain ⟨f, hf⟩ := hsx a.2
    obtain ⟨t, ht, he⟩ := X.exists_regAt f
    exact ⟨t, ht, he.symm ▸ hf⟩
  choose t hreg he using h
  obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.mp (eventually_all.mpr (fun a => (hreg a).eventually))
  refine ⟨⟨W, ho⟩, hx, fun V _ hxV hv a ha => ?_⟩
  have hv' : X.RegOn V (t ⟨a, ha⟩) := fun _ hy => hW (hv hy) _
  exact ⟨hv'.sectionOf, by rw [← toFn_germ x hxV, hv'.germOs_sectionOf, he]⟩

/-- Spread a stalkwise chart into an étale coordinate algebra near x, containing
prescribed rational functions regular at x. -/
lemma chart_affine {x : X} {I : Type} [Finite I] {t : I → X.Os x}
    (ht : π.Chart x t) (z : I → X.Fn) (hz : ∀ i, X.toFn x (t i) = z i)
    (s : Set X.Fn) (hs : s.Finite) (hsx : s ⊆ X.fnLocal x) :
    letI := π.spFn.toAlgebra
    ∃ (R : Subalgebra k X.Fn) (hm : ∀ i, z i ∈ R),
      s ⊆ R ∧ IsFractionRing R X.Fn ∧
      (algebraMap k R).FormalChart (fun i => (⟨z i, hm i⟩ : R)) ∧
      ∀ᶠ y in 𝓝 x, R.toSubring ≤ X.fnLocal y := by
  let := π.spFn.toAlgebra
  obtain ⟨W, hx, hW⟩ := range_eventually s hs hsx
  obtain ⟨V, hxV, _, u, hV, ha, he, -, hc⟩ := ht.exists_affine (isAffineOpen_top _) trivial hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have ez : z = fun i => toFn V (u i) :=
    funext fun i => by rw [← toFn_germ x hxV, he, hz]
  subst z
  let := (toFn V).toAlgebra
  have : IsFractionRing Γ(X, V) X.Fn := functionField_isFractionRing_of_isAffineOpen X V ha
  have hu : (scalar π V).FormalChart u :=
    hc.precomp (.of_bijective Sp.global.bijective)
  obtain ⟨R, hm, e, hf, hc⟩ := chart_image (K := X.Fn) _ (scalar_toFn π) u hu
  refine ⟨R, hm, ?_, hf, hc, ?_⟩
  · change s ⊆ R.toSubring
    rw [e]
    exact hW V hxV hV
  · rw [e]
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    rintro _ ⟨a, rfl⟩
    exact ⟨_, toFn_germ y hy a⟩

end Affine

/-! ## Generic partial evaluation maps

Given any map `Y → X`, not necessarily dominant, there is a partial
evaluation map on function fields, defined on the local ring at
the image of the generic point.
-/

section Eval

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

local notation "η" => genericPoint Y

variable {f : Y ⟶ X} {g : X.Fn → Y.Fn}

lemma IsEval.one (h : IsEval f g) : g 1 = 1 :=
  by simpa using h 1

lemma IsEval.mul (h : IsEval f g) {a b : X.Fn}
    (ha : a ∈ X.fnLocal (f η)) (hb : b ∈ X.fnLocal (f η)) :
    g (a*b) = g a * g b := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [← map_mul, h, h, h, map_mul]

lemma IsEval.pow (h : IsEval f g) {a : X.Fn}
    (ha : a ∈ X.fnLocal (f η)) (n : ℕ) : g (a^n) = g a ^ n := by
  obtain ⟨a, rfl⟩ := ha
  rw [← map_pow, h, h, map_pow]

lemma IsEval.ne_zero (h : IsEval f g) {a : X.Fn}
    (ha : a ∈ X.fnLocal (f η)) (hb : a⁻¹ ∈ X.fnLocal (f η)) (hne : a ≠ 0) :
    g a ≠ 0 :=
  left_ne_zero_of_mul (by rw [← h.mul ha hb, mul_inv_cancel₀ hne, h.one]; exact one_ne_zero)

omit [IsIntegral X] in
lemma at_image_generic (f : Y ⟶ X) (y : Y) {P : X → Prop}
    (h : ∀ᶠ x in 𝓝 (f y), P x) : P (f η) :=
  (h.filter_mono (((genericPoint_spec Y).specializes (show y ∈ Set.univ from trivial)).map
    f.continuous)).self_of_nhds

lemma IsEval.raw (h : IsEval f g) (y : Y) {s : X.Raw} (hs : X.RegAt (f y) s) :
    g (X.atGen s) = Y.atGen (f.rawMap s) := by
  rw [← (at_image_generic f y hs.eventually).toFn]
  exact h _

private lemma eval_extend {F G S : Type} [Field F] [Field G] [CommRing S]
    [Algebra k F] [Algebra k G] (c : k →+* S) (i : S →+* F) (j : S →+* G)
    (hi : Function.Injective i) (fi : ∀ a, i (c a) = algebraMap k F a)
    (gj : ∀ a, j (c a) = algebraMap k G a) :
    ∃ v : Eval k F G, v.R.toSubring = i.range ∧ ∀ a, v.g (i a) = j a := by
  classical
  let := c.toAlgebra
  let t : S →ₐ[k] F := ⟨i, fi⟩
  let e := AlgEquiv.ofInjective t hi
  let p := (⟨j, gj⟩ : S →ₐ[k] G).comp e.symm.toAlgHom
  let g (a : F) := if h : a ∈ t.range then p ⟨a, h⟩ else 0
  have hg (x : t.range) : g x = p x := dite_eq_left x.2
  exact ⟨⟨t.range, p, g, hg⟩, rfl, fun a => (hg (e a)).trans
    (congrArg j (e.symm_apply_apply a))⟩

lemma exists_eval (π : X ⟶ Sp k) (f : Y ⟶ X) :
    letI := π.spFn.toAlgebra
    letI := (f ≫ π).spFn.toAlgebra
    ∃ v : Eval k X.Fn Y.Fn, v.R.toSubring = X.fnLocal (f η) ∧ IsEval f v.g := by
  let := π.spFn.toAlgebra
  let := (f ≫ π).spFn.toAlgebra
  exact eval_extend _ _ _ (X.toFn_injective _) (π.toFn_spOs _)
    (fun a => congrArg Y.atGen (f.comp_spCoord π a).symm)

end Eval

/-! ## Field-level transfer lemmas -/

section Field

variable {k F G I A J : Type} [Field k] [Field F] [Field G]
    [Algebra k F] [Algebra k G] [Fintype I] [DecidableEq I]

open MvPolynomial

/-- In dimension zero, simple scalar tensors suffice. -/
lemma transfer_empty [IsEmpty I] (Z : TargetData k F I A) : Transfer Z := by
  classical
  refine ⟨∅, fun L _ => ⟨∅, 1, ?_⟩⟩
  intro G J B _ _ _ _ _ _ v _ _ b c m
  refine ⟨{1}, fun T => ⟨T, le_rfl, Unit, inferInstance, 1, one_ne_zero, by simp, fun i d => ?_⟩⟩
  rw [map_one, coeff_one, TargetData.jac, Matrix.det_isEmpty]
  have h : v.g 1 = 1 := (v.agree 1).trans (map_one _)
  rw [h, one_pow, one_mul]
  split_ifs
  · exact Submodule.smul_mem _ (⟨_, pow_mem (m i).r_mem T⟩ : (c i).R)
      (Submodule.subset_span (by simp))
  · rw [mul_zero]
    exact zero_mem _

private lemma clears_span (R : Subalgebra k G) (S : Subring G) (h : R.toSubring ≤ S)
    (s : Set G) (u : G) (hu : ∀ a ∈ s, u * a ∈ S)
    {a : G} (ha : a ∈ Submodule.span R s) : u * a ∈ S := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact hu _ ha
  | zero => rw [mul_zero]; exact S.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
  | smul r a _ ha =>
    change u * ((r : G) * a) ∈ S
    rw [mul_left_comm]
    exact S.mul_mem (h r.2) ha

/-- Accounting for the fixed loss module and the prescribed budget.
Here `h` represents the change of frames coefficient of a big bundle.
`h ^ T * t` can be chosen to clear any fixed loss module (`ht`);
`q` represents the chart budget from `Supply`. -/
lemma coeff_budget (R : Subalgebra k G) (S : Subring G) (hR : R.toSubring ≤ S)
    (s : Set G) (T : ℕ) (h p t q : G)
    (hh : h ≠ 0) (hq : q ≠ 0) (hp : (h^2)⁻¹ * (p / q) ∈ S)
    (ht : ∀ a ∈ s, h^T * (t * a) ∈ S)
    (f : MvPolynomial J G →ₐ[G] MvPolynomial J G)
    (P : MvPolynomial J G) (d : J →₀ ℕ)
    (hc : q^T * (f P).coeff d ∈ Submodule.span R s) :
    (f ((t * p^T) • P)).coeff d / h^T ∈ S := by
  have ht' : ∀ a ∈ s, (h^T * t) * a ∈ S := by simpa only [mul_assoc] using ht
  rw [map_smul, coeff_smul_apply, smul_eq_mul]
  have e : t * p^T * (f P).coeff d / h^T =
      ((h^2)⁻¹ * (p / q))^T * (h^T * t * (q^T * (f P).coeff d)) := by
    rw [mul_pow, div_pow, inv_pow, sq, mul_pow]
    field_simp
  rw [e]
  exact S.mul_mem (S.pow_mem hp _) (clears_span R S hR s _ ht' hc)

end Field

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.ChartTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_Big
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Big line bundles: basic API

High powers twisted by any fixed bundle have a section with nonempty affine unit locus
contained in any prescribed nonempty open (on an irreducible qcqs scheme).
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

lemma big_of_section {s : X.Raw} (hs : L.Reg s) (hx : ∃ x, IsUnit (s x))
    (ha : IsAffineOpen (X.unitOpen s)) : Big L :=
  ⟨1, Nat.one_pos, s, by rw [pow_one]; exact hs, hx, ha⟩

variable [IrreducibleSpace X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.isUnit_gen {s : X.Raw}
    (hs : L.Reg s) (hx : ∃ x, IsUnit (s x)) : IsUnit (s (genericPoint X)) := by
  obtain ⟨x, hx⟩ := hx
  exact hs.mem_unitOpen.mp (((genericPoint_spec X).mem_open_set_iff (X.unitOpen s).isOpen).mpr
    ⟨x, trivial, hs.mem_unitOpen.mpr hx⟩)

lemma Eff.exists_section (h : Eff L) : ∃ s : X.Raw, L.Reg s ∧ IsUnit (s (genericPoint X)) :=
  let ⟨s, hs, hx⟩ := h
  ⟨s, hs, hs.isUnit_gen hx⟩

variable [CompactSpace X] [QuasiSeparatedSpace X]

-- Next two proofs adapted from Transcendence.Geo.Proj.AmplePowers.
-- As for IsAmple.exists_unitOpen_le, at the generic point.
lemma Big.exists_unitOpen_le (h : Big L) {U : X.Opens} (hU : genericPoint X ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ genericPoint X ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨_, hU⟩ : U)
    (ht.mem_unitOpen.mpr (ht.isUnit_gen hu))
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

lemma Big.exists_eventually_unitOpen (h : Big L) (M : X.Line)
    {U : X.Opens} (hx : genericPoint X ∈ U) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ IsAffineOpen V ∧ V ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.unitOpen s = V := by
  let x := genericPoint X
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  obtain ⟨W, hxW, hu⟩ := hu.exists_regOn
  obtain ⟨Z, hxZ, hv⟩ := hv.exists_regOn
  obtain ⟨d, hd, t, ht, hxt, ha, hi⟩ :=
    h.exists_unitOpen_le (show x ∈ U ⊓ W ⊓ Z from ⟨⟨hx, hxW⟩, hxZ⟩)
  refine ⟨_, hxt, ha, fun _ hy => (hi hy).1.1, eventually_of_progressions hd fun r => ?_⟩
  have hr : (L^r * M).RegOn (X.unitOpen t) (u ^ r * v).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact fun _ hy => ((hu (hi hy).1.2).pow r).mul (hv (hi hy).2)
  filter_upwards [ht.eventually_extend hr] with n hn
  obtain ⟨s, hs, -, e⟩ := hn
  exact ⟨s, by rwa [pow_add, pow_mul, mul_assoc], by rw [e, Scheme.unitOpen_coe_unit, inf_top_eq]⟩

lemma Big.eventually_eff_big (h : Big L) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, Eff (L^n * M) ∧ Big (L^n * M) := by
  obtain ⟨V, hx, ha, -, h⟩ := h.exists_eventually_unitOpen M (U := ⊤) trivial
  filter_upwards [h] with n hn
  obtain ⟨s, hs, rfl⟩ := hn
  exact ⟨⟨s, hs, _, hs.mem_unitOpen.mp hx⟩, big_of_section hs ⟨_, hs.mem_unitOpen.mp hx⟩ ha⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_SectionOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational sections API

Key identities:
* `RegAt.toFn`: the stalk value of a section equals the generic value times `coeff`.
* `regular_iff`: a rational section is regular iff represented on a neighborhood.
* `regular_everywhere_iff`: rational sections regular everywhere are sections.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

namespace AlgebraicGeometry.Scheme

lemma toFn_inv_mem (X : Scheme.{0}) [IsIntegral X] {x : X} {a : X.Os x} (ha : IsUnit a) :
    (X.toFn x a)⁻¹ ∈ X.fnLocal x := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  exact ⟨b, (inv_eq_of_mul_eq_one_right <| by rw [← map_mul, hb, map_one]).symm⟩

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {x : X} {s t : X.Raw} {f g : X.Fn}

lemma coeff_pow (L : X.Line) (n : ℕ) (x : X) :
    (L ^ n).coeff x = L.coeff x ^ n := map_pow (coeffHom x) L n

lemma coeff_inv (L : X.Line) (x : X) :
    L⁻¹.coeff x = (L.coeff x)⁻¹ := map_inv (coeffHom x) L

lemma Regular.mul (hf : L.Regular x f) (hg : M.Regular x g) :
    (L * M).Regular x (f * g) := by
  rw [Regular, coeff_mul, mul_mul_mul_comm]
  exact mul_mem hf hg

lemma Regular.pow (hf : L.Regular x f) (n : ℕ) :
    (L ^ n).Regular x (f ^ n) := by
  rw [Regular, coeff_pow, ← mul_pow]
  exact pow_mem hf _

lemma RegAt.regular_inv (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    L⁻¹.Regular x (X.atGen s)⁻¹ := by
  rw [Regular, coeff_inv, ← mul_inv, ← hs.toFn]
  exact X.toFn_inv_mem hu

end OAI.NumberTheory.Transcendence.LineBundle

open OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_RationalFunctions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bigness and rational functions

We include the bridge to full Iitaka dimension:
`big_iff`: some positive power has a nonzero section, and
the function field is algebraic over the ratio field of sections
(ratios taken among sections of the same power).

Key to the algebraic ⇒ big direction: each non-generic point has
a nonzero section of some power vanishing there. Else the ratio field
would be contained in the local ring and then the latter would be
a field. Now use constructible-compactness to cover the complement
of a nonempty affine by finitely many such vanishing loci.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] {L : X.Line}

lemma eff_iff_atGen :
    Eff L ↔ ∃ s : X.Raw, L.Reg s ∧ X.atGen s ≠ 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := h.exists_section
    exact ⟨s, hs, (show IsUnit (X.atGen s) from hx).ne_zero⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, genericPoint X, (isUnit_iff_ne_zero (a := X.atGen s)).mpr hx⟩

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma Big.ratio (h : Big L) (f : X.Fn) :
    ∃ (n : ℕ) (s t : X.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
      X.atGen s ≠ 0 ∧ X.atGen t = f * X.atGen s := by
  obtain ⟨r, hr, he⟩ := X.exists_regAt (x := genericPoint X) f
  obtain ⟨U, hx, hr⟩ := hr.exists_regOn
  obtain ⟨d, _, s, hs, hx, _, hi⟩ := h.exists_unitOpen_le hx
  obtain ⟨n, t, ht, heq, _⟩ := (hs.eventually_extend_func (t := r) (fun x h => hr x (hi h))).exists
  refine ⟨d*n, s^n, t, ?_⟩
  rw [pow_mul, map_pow]
  have nz : IsUnit (X.atGen s) := hs.mem_unitOpen.mp hx
  refine ⟨hs.pow _, ht, pow_ne_zero _ nz.ne_zero, ?_⟩
  rw [mul_comm, ← show X.atGen r = f from he]
  exact heq _ hx

lemma Big.eventually_ratios (h : Big L) (M : X.Line) {S : Set X.Fn} (hS : S.Finite) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.atGen s ≠ 0 ∧
      ∀ f ∈ S, ∃ t : X.Raw, (L^n * M).Reg t ∧ X.atGen t = f * X.atGen s := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    filter_upwards [h.eventually_eff_big M] with n hn
    obtain ⟨s, hs, hx⟩ := eff_iff_atGen.mp hn.1
    exact ⟨s, hs, hx, by simp⟩
  | @insert f S _ _ ih =>
    obtain ⟨d, s₀, t₀, hs₀, ht₀, hx₀, he₀⟩ := h.ratio f
    refine eventually_of_add d ?_
    filter_upwards [ih] with n hn
    obtain ⟨s, hs, hx, h⟩ := hn
    rw [pow_add, mul_assoc]
    refine ⟨_, hs₀.mul hs, by rw [map_mul]; exact mul_ne_zero hx₀ hx, ?_⟩
    rintro g (rfl|hg)
    · exact ⟨_, ht₀.mul hs, by rw [map_mul, he₀, mul_assoc, map_mul]⟩
    · obtain ⟨t, ht, he⟩ := h g hg
      exact ⟨_, hs₀.mul ht, by rw [map_mul, he, map_mul, mul_left_comm]⟩

end

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_BigLineBundles
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Budget padding via big lines

Abstracts the accounting with the log-general-type condition on the target
and a big line on the source. We work with rational sections in lines,
padding the tensor budget from the Witt construction. This is to turn a
Jacobian-weighted tensor bound into an actual twisted tensor; no metric
comparisons or slope stability assumptions are needed for this step.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.ChartTransfer

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- A big line absorbs arbitrary finite sets in sufficiently high powers,
even with a fixed twist. -/
lemma big_clears [CompactSpace X] [QuasiSeparatedSpace X]
    {K : X.Line} (hK : Big K) (M : X.Line) (s : Set X.Fn) (hs : s.Finite) :
    ∀ᶠ L : ℕ in atTop, ∃ t : X.Fn, t ≠ 0 ∧
      ∀ x, ∀ d ∈ s, (K ^ L * M).Regular x (t * d) := by
  filter_upwards [hK.eventually_ratios M hs] with L hL
  obtain ⟨t, -, hne, ht⟩ := hL
  refine ⟨X.atGen t, hne, fun x d hd => ?_⟩
  obtain ⟨u, hu, e⟩ := ht d hd
  rw [mul_comm _ d, ← e]
  exact (hu x).regular

lemma exists_padding [CompactSpace X] [QuasiSeparatedSpace X]
    {K : X.Line} (hK : Big K) (M : X.Line) (s : Finset X.Fn)
    {c : X.Fn} (hc : c ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∃ p, Padding K M s c L p := by
  obtain ⟨L, hL, t, hne, ht⟩ := ((eventually_gt_atTop 0).and
    (big_clears hK M _ (s.finite_toSet.insert 1))).exists
  refine ⟨L, hL, t / c^L, div_ne_zero hne (pow_ne_zero _ hc), ?_⟩
  rintro x a ⟨u, hu, e⟩ d hd
  have h := ((hu.regular_inv (Pi.isUnit_iff.mp u.isUnit x)).pow L).mul (ht x d hd)
  rw [inv_pow, inv_mul_cancel_left, e] at h
  rwa [show t / c^L * d / a^L = ((c * a)⁻¹)^L * (t * d) by
    simp only [div_eq_mul_inv, ← inv_pow, mul_inv, mul_pow]; ac_rfl]

/-! ## Regularity on a big open -/

lemma eventually_both_line (M : X.Line) (p : X.Fn) :
    ∀ᶠ x in 𝓝 (genericPoint X), Both x (M.coeff x * p) := by
  filter_upwards [(M.regular_genericPoint p).eventually,
    (M⁻¹.regular_genericPoint p⁻¹).eventually] with x h₁ h₂
  rw [Regular, coeff_inv, ← mul_inv] at h₂
  exact ⟨h₁, h₂⟩

lemma eventually_both (a : X.Fn) :
    ∀ᶠ x in 𝓝 (genericPoint X), Both x a := by
  simpa only [coeff_one, one_mul] using eventually_both_line 1 a

lemma eventually_both_finset (s : Finset X.Fn) :
    ∀ᶠ x in 𝓝 (genericPoint X), ∀ d ∈ s, Both x d := by
  filter_upwards [eventually_all.mpr (fun d : s => eventually_both (X := X) d)]
    with x h d hd
  exact h ⟨d, hd⟩

/-! ## Pulling padding through a partial specialization -/

variable {K M : X.Line} {f : Y ⟶ X} {g : X.Fn → Y.Fn}

local notation "η" => genericPoint Y

/-- Regularity of pullback, even along a non-dominant map. -/
lemma IsEval.regular (h : IsEval f g) (y : Y)
    {a : X.Fn} (ha : M.Regular (f y) a) :
    (f.lineMap M).Regular y (g (M.coeff (f η) * a)) := by
  obtain ⟨s, hs, rfl⟩ := regular_iff.mp ha
  rw [← (at_image_generic f y hs.eventually).toFn, h]
  exact (hs.pull f y).regular

lemma IsEval.ne_zero_line (h : IsEval f g)
    {p : X.Fn} (hp : Both (f η) (M.coeff (f η) * p)) (hne : p ≠ 0) :
    g (M.coeff (f η) * p) ≠ 0 :=
  h.ne_zero hp.1 hp.2 (mul_ne_zero (M.coeff_ne_zero _) hne)

private lemma IsEval.regular_div (h : IsEval f g) (y : Y)
    {p d a : X.Fn} {L : ℕ} (ha : Both (f η) a) (hne : a ≠ 0)
    (hd : d ∈ X.fnLocal (f η)) (hp : M.coeff (f η) * p ∈ X.fnLocal (f η))
    (hr : M.Regular (f y) (p * d / a^L)) :
    (f.lineMap M).Regular y (g (M.coeff (f η) * p) * g d / g a ^ L) := by
  have hr' := at_image_generic f y hr.eventually
  have e : g (M.coeff (f η) * (p * d / a^L)) =
      g (M.coeff (f η) * p) * g d / g a ^ L := by
    rw [eq_div_iff (pow_ne_zero _ (h.ne_zero ha.1 ha.2 hne)),
      ← h.pow ha.1, ← h.mul hp hd, ← h.mul hr' (pow_mem ha.1 L),
      mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hne), mul_assoc]
  rw [← e]
  exact h.regular y hr

variable {s : Finset X.Fn} {c p : X.Fn} {L : ℕ}

/-- Local budget lemma.

Here `q` is the pulled padding. Given an applicable frame on target at `f y`,
we can simultaneously clear the prescribed denominators with a nonzero `r`
*and* afford the budget (`g a ^ L * r`) from `q`.
-/
lemma Padding.budget (hpad : Padding K M s c L p) (h : IsEval f g) (y : Y)
    (hs : ∀ d ∈ s, Both (f η) d) (hp : Both (f η) (M.coeff (f η) * p))
    {a : X.Fn} (ha : Both (f η) a) (hne : a ≠ 0)
    (hf : IsFrame K (f y) (c * a)) :
    let q := g (M.coeff (f η) * p)
    ∃ r : Y.Fn, r ≠ 0 ∧ r ∈ Y.fnLocal y ∧
      (∀ d ∈ s, r * g d ∈ Y.fnLocal y) ∧
      (f.lineMap M).Regular y (q / (g a ^ L * r)) := by
  intro q
  have hq : q ≠ 0 := h.ne_zero_line hp hpad.ne
  have hj : g a ^ L ≠ 0 := pow_ne_zero _ (h.ne_zero ha.1 ha.2 hne)
  let r := (f.lineMap M).coeff y * (q / g a ^ L)
  have hrne : r ≠ 0 := mul_ne_zero ((f.lineMap M).coeff_ne_zero _) (div_ne_zero hq hj)
  have hr (d : X.Fn) (hd : d ∈ insert 1 (s : Set X.Fn)) : r * g d ∈ Y.fnLocal y := by
    have hd' : d ∈ X.fnLocal (f η) := hd.elim
      (fun e => e.symm ▸ one_mem _) (fun h => (hs d h).1)
    dsimp only [r]
    rw [mul_assoc, div_mul_eq_mul_div]
    exact h.regular_div y ha hne hd' hp.1 (hpad.regular _ a hf d hd)
  refine ⟨r, hrne, ?_, fun d hd => hr d (Set.mem_insert_of_mem _ hd), ?_⟩
  · simpa only [h.one, mul_one] using hr 1 (Set.mem_insert _ _)
  · rw [Regular, div_mul_eq_div_div, ← mul_div_assoc, div_self hrne]
    exact one_mem _

/-! ## From a supplied tensor to a twisted tensor -/

section

open WittTransfer MvPolynomial

variable {k F I A J : Type} [Field k] [Field F] [Algebra k F]
  [Fintype I] [DecidableEq I] [Fintype J]
  [Algebra k Y.Fn]
  {Z : TargetData k F I A} {S : Finset F} {v : Eval k F Y.Fn}
  {b : Module.Basis J Y.Fn Ω[Y.Fn⁄k]}

lemma supply_padding [CompactSpace Y] [QuasiSeparatedSpace Y]
    {B : Type} {c : B → Chart k Y.Fn J} {m : ∀ i, Mark Z S v (c i)}
    {N : ℕ} (hsup : Supply L N b c m)
    {H : Y.Line} (hH : Big H) {q : Y.Fn} (hq : q ≠ 0) :
    ∃ (T : ℕ) (Slots : Type) (_ : Fintype Slots) (P : MvPolynomial (Slots × J) Y.Fn),
      P ≠ 0 ∧ P.totalDegree < (N + 1) * T ∧
      ∀ y i, Paid H L q y (c i) (m i) →
        ∀ d, MvPolynomial.coeff d (inBasis b (c i).b P) / H.coeff y ^ T ∈ Y.fnLocal y := by
  obtain ⟨s, hs⟩ := hsup
  obtain ⟨T₀, h⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (big_clears hH 1 _ s.finite_toSet))
  obtain ⟨T, hle, Slots, _, P, hP, hd, hc⟩ := hs T₀
  obtain ⟨hpos, t, ht, hclr⟩ := h T hle
  refine ⟨T, Slots, ‹_›, (t * q^T) • P, smul_ne_zero (mul_ne_zero ht (pow_ne_zero _ hq)) hP,
    lt_of_le_of_lt ((totalDegree_smul_le _ _).trans hd) (by rw [add_mul, one_mul]; omega), ?_⟩
  rintro y i ⟨hR, hne, hr⟩ d
  rw [Regular, coeff_inv, coeff_pow] at hr
  refine coeff_budget _ _ hR _ _ _ _ _ _ (H.coeff_ne_zero _) hne hr ?_ _ _ _ (hc i d)
  simpa only [mul_one, Regular, coeff_pow] using hclr y

end

/-! ## Making a paid chart from pointwise conditions -/

section

open WittTransfer

variable {k F I A J : Type} [Field k] [Field F] [Algebra k F]
  [Fintype I] [DecidableEq I] [Fintype J]
  {Z : TargetData k F I A} {S : Finset F}

lemma exists_paid (π : Y ⟶ Sp k) {H : Y.Line} {q : Y.Fn} {y : Y}
    {t : J → Y.Os y} {z : J → Y.Fn} (ht : π.Chart y t)
    (hz : ∀ j, Y.toFn y (t j) = z j) (hn : ∀ j, z j ≠ 0) :
    letI := π.spFn.toAlgebra
    ∀ (b : Module.Basis J Y.Fn Ω[Y.Fn⁄k]),
    (∀ j, b j = (z j)⁻¹ • KaehlerDifferential.D k Y.Fn (z j)) →
    ∀ (v : Eval k F Y.Fn) (a : A), v.g (Z.jac a) ≠ 0 →
    (∀ i, Monomial y z (v.g (Z.f a i))) →
    ∀ (r : Y.Fn), r ≠ 0 → r ∈ Y.fnLocal y → (∀ d ∈ S, r * v.g d ∈ Y.fnLocal y) →
    (H^2)⁻¹.Regular y (q / (v.g (Z.jac a) ^ L * r)) →
    ∃ (c : Chart k Y.Fn J) (m : Mark Z S v c), c.x = z ∧
      ∀ᶠ x in 𝓝 y, Paid H L q x c m := by
  let := π.spFn.toAlgebra
  intro b hb v a ha hm r hrne hr hclr hreg
  choose u hne hu he using hm
  let s := insert r ((fun d => r * v.g d) '' (S : Set F) ∪
    (Set.range u ∪ Set.range (fun i => (u i)⁻¹)))
  have hs : s.Finite := ((S.finite_toSet.image _).union
    ((Set.finite_range _).union (Set.finite_range _))).insert r
  have hsy : s ⊆ Y.fnLocal y := by
    rintro _ (rfl | ⟨d, hd, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hr
    · exact hclr d hd
    · exact (hu i).1
    · exact (hu i).2
  obtain ⟨R, hzm, hsR, hf, hc, hR⟩ := chart_affine π ht z hz s hs hsy
  let c : Chart k Y.Fn J := ⟨R, hf, z, hzm, hc, hn, b, hb⟩
  let m : Mark Z S v c := ⟨a, r, hsR (.inl rfl), hrne,
    fun d hd => hsR (.inr (.inl ⟨d, hd, rfl⟩)),
    fun i => ⟨u i, hne i,
      hsR (.inr (.inr (.inl ⟨i, rfl⟩))),
      hsR (.inr (.inr (.inr ⟨i, rfl⟩))), he i⟩⟩
  refine ⟨c, m, rfl, ?_⟩
  filter_upwards [hR, hreg.eventually] with x hR' hreg'
  exact ⟨hR', mul_ne_zero (pow_ne_zero _ ha) hrne, hreg'⟩

end

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.ChartTransfer
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line of a boundary

`Cuts I L s` means the regular section `s` of `L` cuts out `I`.
For effective Cartier `I`, this characterizes the pair up to isomorphism.
We realize our chosen section and line, and compare under basic operations.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence LineBundle
open scoped nonZeroDivisors

variable {I J : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

variable {D : Set X} {E : Set Y}

lemma cuts_boundary (h : (boundaryIdeal D).IsCartier) :
    Cuts (boundaryIdeal D) (boundaryLine D) (boundarySection D) :=
  cuts_cartier h

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic operations with SNC boundaries -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData

variable {f : X ⟶ S} {D : Set X}

lemma SNC.smooth (h : SNC f D) : Smooth f :=
  have ⟨_, _, hs, _⟩ := h
  hs.smooth

open CategoryTheory.Limits

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local boundary coordinate systems

We find log charts on relative SNC pairs over reduced bases.
Differential independence in all characteristics is built into the definitions.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

open Scheme.IdealSheafData
open scoped nonZeroDivisors

namespace IsLogChart

variable {z : ι → X.Os x}

lemma regular (h : IsLogChart f D x z) (i : ι) : z i ∈ (X.Os x)⁰ :=
  h.chart.coord.mem_nonZeroDivisors i

lemma ne_zero (h : IsLogChart f D x z) (i : ι) : z i ≠ 0 :=
  nonZeroDivisors.ne_zero (h.regular i)

lemma associated (h : IsLogChart f D x z) (hc : (boundaryIdeal D).IsCartier) :
    Associated (boundarySection D x) (∏ i, z i) := by
  obtain ⟨u, hu, e⟩ := exists_unit_of_span_eq ((cuts_boundary hc).regular hc x)
    (((cuts_boundary hc).stalk x).symm.trans h.eqn)
  exact ⟨hu.unit, (mul_comm _ _).trans e⟩

open Filter Topology

lemma formallyEtale {k : Type} [CommRing k] {π : X ⟶ Sp k} (h : IsLogChart π D x z) :
    letI := (π.spOs x).toAlgebra
    letI := (MvPolynomial.aeval (R := k) z).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial ι k) (X.Os x) := by
  have := (Sp.chart_iff.mp h.chart).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at this
  exact this

end IsLogChart

open KaehlerDifferential

open Scheme.Hom

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

variable [IsIntegral X]

lemma chart_atGen {z : ι → X.Os x} (h : f.Chart x z) :
    f.Chart (genericPoint X) (X.toFn x ∘ z) := by
  choose s hs he using fun i => X.exists_regAt (z i)
  have he' : (fun i => s i x) = z := funext he
  subst z
  have hg : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have e : (X.toFn x ∘ (fun i => s i x) : ι → X.Os (genericPoint X)) =
      fun i => s i (genericPoint X) := funext fun i => (hs i).toFn
  rw [e]
  exact (h.eventually s hs).filter_mono hg |>.self_of_nhds

lemma chart_formal_atGen {k : Type} [Field k] {π : X ⟶ Sp k}
    {z : ι → X.Os x} (h : π.Chart x z) :
    π.spFn.FormalChart (X.toFn x ∘ z) := by
  have := (Sp.chart_iff.mp (chart_atGen h)).2
  change (π.pt X.ptFn).toRingHom.FormalChart _ at this
  rwa [π.pt_ptFn_sp, Sp.toRingHom_pt] at this

lemma IsLogChart.toFn_ne_zero {z : ι → X.Os x} (h : IsLogChart f D x z) (i : ι) :
    X.toFn x (z i) ≠ 0 :=
  (map_ne_zero_iff _ (X.toFn_injective x)).mpr (h.ne_zero i)

lemma IsLogChart.dlog_basis {k : Type} [Field k] {π : X ⟶ Sp k}
    {z : ι → X.Os x} (h : IsLogChart π D x z) :
    letI := π.spFn.toAlgebra
    ∃ e : Module.Basis ι X.Fn Ω[X.Fn⁄k], ∀ i,
      e i = (X.toFn x (z i))⁻¹ • KaehlerDifferential.D k X.Fn (X.toFn x (z i)) := by
  let := π.spFn.toAlgebra
  have hc : (algebraMap k X.Fn).FormalChart (X.toFn x ∘ z) := chart_formal_atGen h.chart
  refine ⟨hc.basis.isUnitSMul (fun i => (isUnit_iff_ne_zero.mpr (h.toFn_ne_zero i)).inv), ?_⟩
  intro i
  rw [Module.Basis.isUnitSMul_apply, hc.basis_apply]
  rfl

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Monomial
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomials in a log chart

On NC pairs over fields. Using `LogSch.DivisorFacts` we translate a log chart into a
free chart of the divisorial log structure. Hence every germ invertible off
the boundary is associated to a monomial in chart coordinates.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Prelog LogSch

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι : Type}

section

variable {A B : Type} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}

variable {f : A →+* B} {z : ι → A}

lemma FreeGenerators.monomial [Fintype ι] (h : FreeGenerators P z) (hP : P.IsLog)
    (m : P.M) : ∃ n : ι → ℕ, Associated (P.α m) (∏ i, z i ^ n i) := by
  obtain ⟨w, hw, e⟩ := h
  obtain ⟨k, u, rfl⟩ := hw.surj hP m
  refine ⟨k.toAdd, Associated.symm ⟨u, ?_⟩⟩
  simp only [map_mul, IsLog.α_unit, FreeM.lift_fintype, map_prod, map_pow, e]

end

variable {X Y : Scheme.{0}} {D : Set X}

open Filter Topology

variable {k : Type} [Field k] {π : X ⟶ Sp k} {x : X} {z : ι → X.Os x}

open AffineSpace

namespace IsLogChart

variable [Fintype ι]

lemma monomial (h : IsLogChart π D x z) (hD : NC π D)
    {s : X.Raw} (hs : X.RegAt x s)
    (hu : ∀ᶠ y in 𝓝 x, y ∉ D → IsUnit (s y)) :
    ∃ n : ι → ℕ, Associated (s x) (∏ i, z i ^ n i) :=
  (h.freeGenerators hD).monomial ((divisorial X Dᶜ).isLog x)
    ⟨s x, (mem_divisorialSub X Dᶜ hs).mpr hu⟩

end IsLogChart

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_FunctionFieldExtension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field lemmas (finite generation, proper case extension)
-/

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type} [CommRing A] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp A)

lemma essFiniteType_spFn [LocallyOfFinitePresentation π] :
    letI := π.spFn.toAlgebra
    Algebra.EssFiniteType A X.Fn := by
  change π.spFn.EssFiniteType
  rw [← Sp.toRingHom_pt π.spFn, ← π.pt_ptFn_sp]
  exact (π.fpAt (genericPoint X)).essFiniteType_affine

end AlgebraicGeometry.Scheme.Hom
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_DenseOpen_GeometricTransfer
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform open: the geometric transfer step

Given the algebraic (Witt) tensor transfer statement and the arc
criterion for determinant positivity, we deduce the geometric dense
open theorem on log pairs.
-/

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen

open WittTransfer

namespace ChartTransfer

variable {k : Type} [Field k]
  {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  {π : X ⟶ Sp k} {D : Set X}
  {n : ℕ}

/-! ## Local-to-global tools -/

variable {x : X} {z : Fin n → X.Fn}

lemma Coords.raw (h : Coords π D x z) :
    ∃ s : Fin n → X.Raw, (∀ i, X.RegAt x (s i)) ∧
      IsLogChart π D x (fun i => s i x) ∧ ∀ i, X.atGen (s i) = z i := by
  obtain ⟨t, ht, he⟩ := h
  choose s hs e using fun i => X.exists_regAt (t i)
  exact ⟨s, hs, by rwa [funext e], fun i => by rw [← (hs i).toFn, e, he]⟩

lemma Coords.ne (h : Coords π D x z) (i : Fin n) : z i ≠ 0 := by
  obtain ⟨t, ht, he⟩ := h
  rw [← he]
  exact ht.toFn_ne_zero i

lemma Coords.eventually (h : Coords π D x z) (hsnc : SNC π D) :
    ∀ᶠ y in 𝓝 x, Coords π D y z := by
  obtain ⟨s, hs, hc, he⟩ := h.raw
  filter_upwards [hc.eventually s hs hsnc.isCartier,
    eventually_all.mpr (fun i => (hs i).eventually)] with y hy hr
  exact ⟨_, hy, fun i => (hr i).toFn.trans (he i)⟩

lemma finite_cover {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {A : Type*} (P : T → A → Prop) (h : ∀ x : T, ∃ a, ∀ᶠ y in 𝓝 x, P y a) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (z : B → A),
      (∀ b, ∃ x, P x (z b)) ∧ ∀ x, ∃ b, P x (z b) := by
  choose a ha using h
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | P y (a x)}) (fun x _ => ha x)
  have cover (y : T) : ∃ b : s, P y (a b) := by
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact ⟨⟨x, hx⟩, hy⟩
  exact ⟨s, inferInstance, ⟨(cover (Classical.ofNonempty)).choose⟩, fun b => a b,
    fun b => ⟨b, (ha b).self_of_nhds⟩, cover⟩

/-! ## Target data -/

open Module

private lemma det_formula {F : Type} [Field F] [Algebra k F]
    (b : Basis (Fin n) F Ω[F⁄k]) (z : Fin n → F) :
    (Matrix.of fun i j => b.coord j (KaehlerDifferential.D k F (z i)) / z i).det =
      b.det (fun i => (z i)⁻¹ • KaehlerDifferential.D k F (z i)) := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  change _ / z j = b.coord i (_ • _)
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]

lemma Coords.dlog_basis (h : Coords π D x z) :
    letI := π.spFn.toAlgebra
    ∃ e : Basis (Fin n) X.Fn Ω[X.Fn⁄k],
      ∀ i, e i = (z i)⁻¹ • KaehlerDifferential.D k X.Fn (z i) := by
  obtain ⟨t, ht, he⟩ := h
  rw [← funext he]
  exact ht.dlog_basis

/-- A finite log atlas on the target, with étale coordinates, a pilot
basis of differentials, and log Jacobian representing each chart's local
generator in that basis (up to one fixed global rational scaling). -/
lemma target (gen : ChartGeneratorThm) [CompactSpace X] (h : SNC π D) :
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (Z : TargetData k X.Fn (Fin n) A) (c : X.Fn),
      c ≠ 0 ∧ ∀ x, ∃ a, Coords π D x (Z.f a) ∧
        IsFrame (logCanonical π D) x (c * Z.jac a) := by
  let := π.spFn.toAlgebra
  obtain ⟨n, b₀, c, hn, hc, hframe⟩ := gen h
  obtain ⟨t, ht⟩ := h.exists_logChart (genericPoint X) (hn _)
  have hb : (algebraMap k X.Fn).FormalChart (X.toFn _ ∘ t) :=
    chart_formal_atGen ht.chart
  let b := hb.basis

  have hcov (x : X) : ∃ z : Fin n → X.Fn, ∀ᶠ y in 𝓝 x, Coords π D y z := by
    obtain ⟨t, ht⟩ := h.exists_logChart x (hn x)
    exact ⟨_, Coords.eventually ⟨t, ht, fun _ => rfl⟩ h⟩
  obtain ⟨A, _, _, z, hz, hcover⟩ := finite_cover (Coords π D) hcov
  let Z : TargetData k X.Fn (Fin n) A := {
    t := X.toFn _ ∘ t
    b := b
    hb := hb.basis_apply
    f := z
    hf := fun a => (hz a).choose_spec.ne
    hne := fun a => by
      obtain ⟨e, he⟩ := (hz a).choose_spec.dlog_basis
      rw [det_formula, ← funext he]
      exact (b.isUnit_det e).ne_zero }
  refine ⟨n, A, ‹_›, ‹_›, Z, c * b₀.det b,
    mul_ne_zero hc (b₀.isUnit_det b).ne_zero, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hcover x
  refine ⟨a, ha, ?_⟩
  change Coords π D x (Z.f a) at ha
  obtain ⟨w, hw, he⟩ := ha
  obtain ⟨e, he'⟩ := hw.dlog_basis
  rw [mul_assoc, TargetData.jac, det_formula, ← funext he, ← funext he',
    show Z.b = b from rfl, Basis.det_mul_det, funext he']
  exact hframe x w hw

/-! ## Source criterion -/

/-- Abstract source step. It suffices to make a paid mark locally on the source,
persisting on a neighborhood, given supply for any finite family of marks. -/
lemma source (gen : ChartGeneratorThm) (arc : ArcGoal)
    [CharZero k] (ρ : Y ⟶ Sp k) [IsProjective ρ] {E : Set Y}
    (h : SNC ρ E) {H : Y.Line} (hH : Big H) {q : Y.Fn} (hq : q ≠ 0)
    {F A : Type} [Field F] [Algebra k F]
    (Z : TargetData k F (Fin n) A) (S : Finset F) (L N : ℕ) :
    letI := ρ.spFn.toAlgebra
    ∀ v : Eval k F Y.Fn,
      (∀ (d : ℕ) {B : Type} [Fintype B] [Nonempty B]
          (b : Basis (Fin d) Y.Fn Ω[Y.Fn⁄k])
          (c : B → Chart k Y.Fn (Fin d)) (m : ∀ i, Mark Z S v (c i)),
          Supply L N b c m) →
      (∀ (d : ℕ) (y : Y) (z : Fin d → Y.Fn), Coords ρ E y z →
        ∃ (c : Chart k Y.Fn (Fin d)) (m : Mark Z S v c), c.x = z ∧
          ∀ᶠ y' in 𝓝 y, Paid H L q y' c m) →
      QEff (logCanonical ρ E ^ (N + 1) / H) := by
  let := ρ.spFn.toAlgebra
  intro v hsup hlocal
  have := h.smooth
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have := quasiSeparatedSpace_of_quasiSeparated ρ
  obtain ⟨d, b, r, hd, hr, hf⟩ := gen h
  let P (y : Y) (p : Σ c : Chart k Y.Fn (Fin d), Mark Z S v c) :=
    Coords ρ E y p.1.x ∧ Paid H L q y p.1 p.2
  have hp (y : Y) : ∃ p, ∀ᶠ y' in 𝓝 y, P y' p := by
    obtain ⟨t, ht⟩ := h.exists_logChart y (hd y)
    have hz : Coords ρ E y _ := ⟨t, ht, fun i => rfl⟩
    obtain ⟨c, m, he, hmk⟩ := hlocal d y _ hz
    rw [← he] at hz
    exact ⟨⟨c, m⟩, (hz.eventually h).and hmk⟩
  obtain ⟨B, _, _, p, -, hcov⟩ := finite_cover P hp
  obtain ⟨T, Slots, _, R, hne, hdeg, hcoeff⟩ :=
    supply_padding (hsup d b (fun i => (p i).1) (fun i => (p i).2)) hH hq
  refine arc ρ _ _ _ _ (cuts_boundary h.isCartier).reg hH d b r hr R T _ hne hdeg ?_
  intro y
  obtain ⟨i, ⟨t, ht, he⟩, hpaid⟩ := hcov y
  have hb (j) : (p i).1.b j = dlog k (Y.toFn y (t j)) := by
    rw [he]
    exact (p i).1.hb _
  refine ⟨t, _, ht.formallyEtale, ht.ne_zero, ht.associated h.isCartier, hb, ?_,
    hcoeff y i hpaid⟩
  obtain ⟨u, hu, e⟩ := hf y t ht
  rw [funext hb]
  exact ⟨(u : Y.Raw), hu, Pi.isUnit_iff.mp u.isUnit _, e⟩

/-! ## Local payoff -/

variable {f : Y ⟶ X}

lemma monomial {g : X.Fn → Y.Fn} (hg : IsEval f g)
    (h : SNC π D) (hY : SNC (f ≫ π) (f ⁻¹' D))
    {d : ℕ} (y : Y) (w : Fin d → Y.Fn)
    (hw : Coords (f ≫ π) (f ⁻¹' D) y w)
    (hz : Coords π D (f y) z) (i : Fin n) :
    Monomial y w (g (z i)) := by
  obtain ⟨s, hs, hc, he⟩ := hz.raw
  obtain ⟨t, ht, e⟩ := hw
  have hr : Y.RegAt y (f.rawMap (s i)) := (hs i).map f y
  have hu : ∀ᶠ y' in 𝓝 y, y' ∉ f ⁻¹' D → IsUnit (f.rawMap (s i) y') := by
    filter_upwards [f.continuous.continuousAt.eventually (hc.eventually s hs h.isCartier)]
      with y' hc' hy'
    exact (hc'.isUnit_off h.isClosed hy' i).map (f.mapOs _)
  obtain ⟨m, hm⟩ := ht.monomial hY.nc hr hu
  obtain ⟨u, eu⟩ := hm.symm
  refine ⟨Y.toFn y u, (u.isUnit.map _).ne_zero,
    ⟨Y.toFn_mem .., Y.toFn_inv_mem u.isUnit⟩, m, ?_⟩
  rw [← he, hg.raw y (hs i), ← hr.toFn, ← eu, map_mul, mul_comm, map_prod]
  simp only [map_pow, e]

end ChartTransfer

/-! ## Assembly -/

open ChartTransfer

/-- Geometric transfer, deduced from chart-compatibility,
the Witt theorem, and the arc criterion. -/
theorem denseOpen_step_s843_oai
    (gen : ChartGeneratorThm) (wt : WittTransfer.TransferTheorem) (arc : ArcGoal) :
    DenseOpenTheorem := by
  intro k _ _ _ X π _ _ D h hK H
  -- Fix atlas and Witt denominators on target
  let := π.spFn.toAlgebra
  have := h.smooth
  have := π.essFiniteType_spFn
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, A, _, _, Z, c, hc, hcover⟩ := target gen h
  have ht : Transfer Z := by
    cases isEmpty_or_nonempty (Fin n)
    · exact transfer_empty Z
    · exact wt Z
  obtain ⟨S, hS⟩ := ht
  -- Freeze the exponent; this puts a bound on the cost of the future supplies.
  let M := (H ^ 2)⁻¹
  obtain ⟨L, hL, p, hpad⟩ := exists_padding hK M S hc
  obtain ⟨E, N, hwt⟩ := hS L hL
  -- Conditions cutting out the open
  obtain ⟨U, hU, ho, hn⟩ := mem_nhds_iff.mp ((eventually_both_finset S).and
    ((eventually_both_finset E).and ((eventually_both_line M p).and
      (eventually_all.mpr (fun a => eventually_both (Z.jac a))))))
  refine ⟨U, ho, ⟨_, hn⟩, N + 1, Nat.succ_pos _, ?_⟩
  -- Source Y and partial specialization v
  rintro Y f _ _ _ hY hH ⟨y₀, hy₀⟩
  let := (f ≫ π).spFn.toAlgebra
  have := hY.smooth
  have := (f ≫ π).essFiniteType_spFn
  let x := f (genericPoint Y)
  have hx : x ∈ U := at_image_generic f y₀ (ho.eventually_mem hy₀)
  obtain ⟨hs, he, hp, hj⟩ := hU hx
  obtain ⟨v, hdom, hg⟩ := exists_eval π f
  have good {T : Finset X.Fn} (hT : ∀ d ∈ T, Both x d) : v.Good T := by
    intro d hd
    change d ∈ v.R.toSubring ∧ d⁻¹ ∈ v.R.toSubring
    rw [hdom]
    exact hT d hd
  -- Source criterion reduces to producing a paid mark locally
  refine source gen arc _ hY hH (hg.ne_zero_line hp hpad.ne) Z S L N v
    (fun _ _ _ _ => hwt v (good hs) (good he)) ?_
  intro d y w hw
  obtain ⟨a, ha, hf⟩ := hcover (f y)
  obtain ⟨r, hr, hrmem, hclr, hreg⟩ :=
    hpad.budget hg y hs hp (hj a) (Z.hne a) hf
  rw [show f.lineMap M = ((f.lineMap H)^2)⁻¹ by unfold M; rw [map_inv, map_pow]]
    at hreg
  obtain ⟨b, hb⟩ := hw.dlog_basis
  obtain ⟨t, ht, ht'⟩ := hw
  exact exists_paid _ ht.chart ht' (Coords.ne ⟨_, ht, ht'⟩) b hb v a
    (hg.ne_zero (hj a).1 (hj a).2 (Z.hne a))
    (monomial hg h hY y w ⟨_, ht, ht'⟩ ha) r hr hrmem hclr hreg

end OAI.NumberTheory.Vojta.Geometry.DenseOpen
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Geometry.DenseOpen.denseOpen_step_s843_oai := @OAI.NumberTheory.Vojta.Geometry.DenseOpen.denseOpen_step_s843_oai
