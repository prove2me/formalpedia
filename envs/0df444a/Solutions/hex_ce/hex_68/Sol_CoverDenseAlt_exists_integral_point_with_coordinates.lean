-- Prove2me | solution 1 for CoverDenseAlt.exists_integral_point_with_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:23:51.487423+00:00
-- url     : https://prove2.me/submissions/65adea14-1e92-4122-936b-b31a31a3f5bb

import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
import Definitions.hex_65.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModelStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_fa.hex_4d.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsIntegralPointWithCoordinates
import Theorems.hex_28.hex_5a.Thm_CoverDenseAlt_PtExt_ext_dedekind
import Theorems.hex_29.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_isProper_of_coordTie
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_T_finite_type_over_integers_model
import Theorems.hex_16.hex_54.Thm_GlobalTheory_T_local_ring_points_existsUnique
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X), CharZero Ω → (∀ q : X, genPt ξ ⤳ q) → CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (L : Type) [Field L] [NumberField L], ∀ w ∈ Small.ptsOver L (mCoordIdeal y), ∃ z : Sp (𝓞 L) ⟶ X, CoordsAt ξ y (spMap (algebraMap (𝓞 L) L) ≫ z) w := by
  classical
  intro X Ω _ K _ J _ y ξ _ hall tie L _ _ w hw
  obtain ⟨zL, ⟨-, hz⟩, -⟩ := (GlobalTheory.T.local_ring_points_existsUnique X Ω ξ K J y tie L).1 w
    (fun k => (hw.1 k).imp fun _ h => isUnit_iff_ne_zero.mpr h) hw.2
  obtain ⟨s, h1, h2, -⟩ := GlobalTheory.T.finite_type_over_integers_model X Ω ξ _ _ hall tie
  have := GlobalTheory.CompanionTheory.Ar.Flat.LocModel.isProper_of_coordTie hall tie s
  obtain ⟨z, hz'⟩ := PtExt.ext_dedekind (R := 𝓞 L) s zL
  exact ⟨z, hz' ▸ hz⟩
end CoverDenseAlt
