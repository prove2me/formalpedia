-- Prove2me | solution 1 for GlobalTheory.SplitKernel.exists_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:33.395728+00:00
-- url     : https://prove2.me/submissions/7e713009-456c-4f76-ba98-d8b8166870f5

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
import Theorems.hex_f2.hex_73.Thm_GlobalTheory_JetSer_jetAlg
import Theorems.hex_21.hex_24.Thm_GlobalTheory_SplitKernel_exists_jet_pt
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt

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
theorem solution {x : Fam G (Fin d)} (hu : IsUnivChart G d x) (C : Chart G) :
    ∃ τ : Γ(G.left, C.U) →ₐ[V] MvPowerSeries (Fin d) V, ∀ m,
      ∃ h : Γ(G.left, C.U) →ₐ[V] JetR V (Fin d) m, x m = pt C h ∧ ∀ s, toJet m (τ s) = h s := by
  obtain ⟨J1, -, J3, J4, -⟩ := jetAlg V (Fin d)
  choose h hh using exists_jet_pt hu C
  choose T hT hT' using J1
  have hc : ∀ m, (jetTruncR V (Fin d) m).comp (h (m + 1)) = h m := fun m =>
    pt_injective C (by rw [← spMap_pt, ← hh, ← hh, hu.1 m])
  choose τ hτ using fun s => J4 (fun m => h m s) fun m => DFunLike.congr_fun (hc m) s
  have hτ' : ∀ s m, T m (τ s) = h m s := fun s m => (hT m _).trans (hτ s m)
  have ext : ∀ g g', (∀ m, T m g = T m g') → g = g' := fun g g' H =>
    J3 g g' fun m => by rw [← hT, ← hT, H]
  refine ⟨⟨⟨⟨⟨τ, ext _ _ fun m => ?_⟩, fun a b => ext _ _ fun m => ?_⟩, ext _ _ fun m => ?_,
    fun a b => ext _ _ fun m => ?_⟩, fun c => ext _ _ fun m => ?_⟩, fun m => ⟨h m, hh m, fun s => hτ s m⟩⟩
  · simp only [hτ', map_one]
  · simp only [hτ', map_mul]
  · simp only [hτ', map_zero]
  · simp only [hτ', map_add]
  · simp only [hτ', AlgHom.commutes]
