-- Prove2me | solution 1 for GlobalTheory.Ker.Mean.measure_lt_top_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:21:24.001476+00:00
-- url     : https://prove2.me/submissions/ee2b46bb-4c58-4e0d-a80d-65169ae2b1f8

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_e4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFn
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledGaussianKernelDiagonalTranslationInvarianStatement
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensityStatement
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical Pointwise
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Mean
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
namespace GlobalTheory.Ker.Mean
theorem _root_.solution (L : AddSubgroup V) [Countable L]
    (hL : ⊤ ≤ Submodule.span ℝ (L : Set V)) {F : Set V} (hF : IsAddFundamentalDomain L F μ) :
    μ F < ⊤ := by
  let b := Module.Basis.ofSpan hL
  have hb : Set.range b ⊆ L := Module.Basis.ofSpan_subset hL
  haveI := FiniteDimensional.fintypeBasisIndex b
  have hS : μ (ZSpan.fundamentalDomain b) < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  refine lt_of_le_of_lt ?_ hS
  rw [hF.measure_eq_tsum (ZSpan.fundamentalDomain b)]
  refine le_trans (measure_mono ?_) (measure_iUnion_le _)
  intro v hv
  have h1 : (ZSpan.floor b v : V) ∈ L := by
    have : Submodule.span ℤ (Set.range b) ≤ L.toIntSubmodule := Submodule.span_le.2 hb
    exact this (ZSpan.floor b v).2
  refine Set.mem_iUnion.2 ⟨⟨_, h1⟩, ⟨ZSpan.fract b v, ZSpan.fract_mem_fundamentalDomain b v, ?_⟩, hv⟩
  change (ZSpan.floor b v : V) + ZSpan.fract b v = v
  rw [ZSpan.fract_apply]; abel
end GlobalTheory.Ker.Mean
