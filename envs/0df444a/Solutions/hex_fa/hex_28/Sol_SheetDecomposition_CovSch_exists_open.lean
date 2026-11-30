-- Prove2me | solution 1 for SheetDecomposition.CovSch.exists_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:29:49.545132+00:00
-- url     : https://prove2.me/submissions/1e978c5d-6c86-4118-8787-4fd4724d9e18

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Theorems.hex_96.hex_51.Thm_SheetDecomposition_CovSch_val_res
import Theorems.hex_05.hex_cb.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_res
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovSch
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {X Y : Scheme.{0}} {F : Type} [Field F]
variable {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
namespace SheetDecomposition.CovSch
theorem _root_.solution (hξ : IsCptGen ξ) (T : Set Ω) (hT : T.Finite) (U₁ : X.Opens) (h₁ : centre ξ ∈ U₁) :
    ∃ (U : X.Opens) (h : centre ξ ∈ U), U ≤ U₁ ∧ T ⊆ Set.range (val ξ U h) := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨U₁, h₁, le_rfl, Set.empty_subset _⟩
  | @insert a T _ _ ih =>
    obtain ⟨U, h, hU, hT⟩ := ih
    obtain ⟨g, rfl⟩ := hξ.bij.2 a
    obtain ⟨V, hV, s, rfl⟩ := X.presheaf.exists_germ_eq g
    refine ⟨U ⊓ V, ⟨h, hV⟩, inf_le_left.trans hU, Set.insert_subset ⟨_, val_res ξ inf_le_right _ s⟩ ?_⟩
    intro b hb
    obtain ⟨s', rfl⟩ := hT hb
    exact ⟨_, val_res ξ inf_le_left _ s'⟩
end SheetDecomposition.CovSch
