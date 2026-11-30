-- Prove2me | solution 1 for PositivityTheory.Xgn.t_join_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:02:38.586881+00:00
-- url     : https://prove2.me/submissions/3116da48-aee9-4fcb-99ef-ef86cc5045ca

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_9f.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinTwoModels
import Definitions.hex_0c.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PConeTrdegFnField
import Definitions.hex_cf.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PAdjoinTrdegAdd
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Theorems.hex_e4.hex_a6.Thm_PositivityTheory_Xgn_A_join_model_trdeg_add
import Theorems.hex_88.hex_f6.Thm_PositivityTheory_Xgn_A_join_model_isModelOver_iff
import Theorems.hex_30.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_isModelOver_iff_72f2abf14dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d r : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → ∀ (K' : Type) [Fintype K'] [DecidableEq K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (z : (Σ k, ι' k) → Ω), (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → ∀ t : Fin r → Ω, AlgebraicIndependent (fnField O x) t → (∀ i, t i ∈ fnField O (joinCoord x z)) → (∀ v ∈ fnField O (joinCoord x z), IsAlgebraic (IntermediateField.adjoin (fnField O x) (Set.range t)) v) → GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) (d + r) := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x d r hx K' _ _ ι' _ z hz t hind hmem halg
  obtain ⟨hK, hx0, hinj, hT⟩ := (PositivityTheory.Xgn.A_join_model.isModelOver_iff x d).1 hx
  refine (PositivityTheory.Xgn.A_join_model.isModelOver_iff (joinCoord x z) (d + r)).2 ⟨inferInstance, ?_, hinj, ?_⟩
  · rintro (k | k)
    · exact hx0 k
    · exact hz k
  · have hle : fnField O x ≤ fnField O (joinCoord x z) := by
      refine Subfield.closure_le.2 ?_
      rintro _ (⟨a, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨⟨.inl k, (i, j)⟩, rfl⟩)
    rw [PositivityTheory.Xgn.A_join_model.trdeg_add hinj _ _ hle
      (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)) t hind hmem halg, map_add, map_natCast, hT,
      Nat.cast_add]
end PositivityTheory.Xgn
