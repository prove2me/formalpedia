-- Prove2me | solution 1 for GlobalTheory.SplitKernel.sub_mem_of_toJet_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:55.215097+00:00
-- url     : https://prove2.me/submissions/a684383c-1cc7-40bf-a93b-98e5180ccd76

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_8b.hex_cf.Thm_GlobalTheory_algHom_sub_aeval_truncTotal_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitKernel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev comp1)
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
theorem solution {S : Type} [CommRing S] [Algebra V S] (φ : MvPowerSeries (Fin d) V →ₐ[V] S) {J : Ideal S}
    (hφ : ∀ i, φ (X i) ∈ J) (m : ℕ) {g g' : MvPowerSeries (Fin d) V} (h : toJet m g = toJet m g') :
    φ g - φ g' ∈ J ^ (m + 1) := by
  have h1 := GlobalTheory.algHom_sub_aeval_truncTotal_mem φ hφ (m + 1) g
  have h2 := GlobalTheory.algHom_sub_aeval_truncTotal_mem φ hφ (m + 1) g'
  have h3 : Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) V)) ≤
      J.comap (MvPolynomial.aeval (R := V) fun i => φ (X i)) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using hφ j
  have h4 := Ideal.le_comap_pow _ (m + 1) (Ideal.pow_right_mono h3 (m + 1) (Ideal.Quotient.eq.1 h))
  rw [Ideal.mem_comap, map_sub] at h4
  have := Ideal.sub_mem _ (Ideal.add_mem _ h1 h4) h2
  convert this using 1
  ring
