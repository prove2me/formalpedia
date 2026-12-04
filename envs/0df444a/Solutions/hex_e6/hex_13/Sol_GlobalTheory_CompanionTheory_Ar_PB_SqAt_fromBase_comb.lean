-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SqAt.fromBase_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:13:38.963961+00:00
-- url     : https://prove2.me/submissions/9eb948df-a48a-4763-8e7a-c9e34958d04d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareBaseIntersectionStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_0a.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PZeroSetNull
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_cf.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsHomogeneousGrL
import Definitions.hex_f2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquareSystemPolarVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SqAt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {σ : Type} [Fintype σ]
namespace GlobalTheory.CompanionTheory.Ar.PB.SqAt
theorem _root_.solution {k₀ : K} (B : σ → HermLine ι) (a₀ : σ) (n : σ → ℤ) (hn : n a₀ = 0)
    (hb : ∀ a, a ≠ a₀ → FromBase k₀ (B a)) : FromBase k₀ (combLine B n) := by
  constructor
  · show ∑ x, n x * (B x).a k₀ = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : x = a₀
    · rw [h, hn, zero_mul]
    · rw [(hb x h).1, mul_zero]
  · intro z z' hz
    show ∏ x, (B x).h z ^ n x = ∏ x, (B x).h z' ^ n x
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases h : x = a₀
    · rw [h, hn, zpow_zero, zpow_zero]
    · rw [(hb x h).2 z z' hz]
end GlobalTheory.CompanionTheory.Ar.PB.SqAt
