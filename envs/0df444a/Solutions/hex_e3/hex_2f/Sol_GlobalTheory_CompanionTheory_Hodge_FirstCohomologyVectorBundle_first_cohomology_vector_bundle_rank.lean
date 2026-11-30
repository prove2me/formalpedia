-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle.first_cohomology_vector_bundle_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:55:14.816181+00:00
-- url     : https://prove2.me/submissions/a85ec794-2d87-4d89-9aae-29f30eedd05e

import Mathlib
import Definitions.hex_ac.hex_37.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_IsPullbackH2Structure
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_11.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyVectorBundleRank
import Theorems.hex_c8.hex_9e.Thm_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_exists_base
import Theorems.hex_92.hex_53.Thm_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_vb_of_bijective
import Theorems.hex_78.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_vb_of_bijective__985c0bb3ae7f
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_CompanionTheory_Hodge_FirstCohomologyVectorBundle_finrank_of_vb
import Theorems.hex_1c.hex_08.Thm_GlobalTheory_CechDR_existsUnique_isPullO
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle
namespace GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle
theorem _root_.solution : DescentSt → LowSt → SysBCSt → PerfSt → SteinSt → H1StructureFieldDim → SmallLiftSt → PerfVBSt → H1StructureBundle := by
  intro hD hL hB hP hS hK hT hV R _ A _ g hA hg
  have : IsProper A.hom := hA.proper
  have : IsSeparated A.hom := inferInstance
  have : Smooth A.hom := hg.smooth
  obtain ⟨P, iP, fP, S, hPerf⟩ := hP R A.left A.hom inferInstance inferInstance
  have low : ∀ {R₀ : Type} [CommRing R₀] (A₀ : Over (Sp R₀)) [GrpObj A₀], IsAbelianScheme A₀ →
      ∀ (S₀ : Sys A₀.left P), Function.Bijective (resSys A₀.hom S₀).pull1 ∧
        (Stein (OAff A₀.hom) ↔ Stein (OSys A₀.hom S₀)) := fun {R₀} _ A₀ _ h₀ S₀ => by
    have : IsProper A₀.hom := h₀.proper
    obtain ⟨b1, -, st⟩ := hL R₀ _ _ _ _ _ (hD R₀ A₀.left A₀.hom inferInstance P S₀)
    exact ⟨b1, st⟩
  refine vb_of_bijective' (resSys A.hom S) (low A hA S).1 (hV R P (OSys A.hom S) g hPerf ?_ ?_ ?_)
  · intro R' _ _
    obtain ⟨A', _, φ, hA', hg', h⟩ := exists_base A hA hg R'
    obtain ⟨S', m, -⟩ := hB R R' A.left A'.left A.hom A'.hom φ h inferInstance P S
    exact ⟨OSys A'.hom S', m, (low A' hA' S').2.1 (hS R' A' g hA' hg')⟩
  · intro k _ _
    obtain ⟨A', _, φ, hA', hg', h⟩ := exists_base A hA hg k
    obtain ⟨S', m, -⟩ := hB R k A.left A'.left A.hom A'.hom φ h inferInstance P S
    exact ⟨OSys A'.hom S', m, finrank_of_vb
      (vb_of_bijective _ (low A' hA' S').1 (hK k A' g hA' hg' (Field.toIsField k)))⟩
  · intro B _ _ _ t ht
    obtain ⟨A', _, φ, hA', hg', h⟩ := exists_base A hA hg B
    obtain ⟨S', m, -⟩ := hB R B A.left A'.left A.hom A'.hom φ h inferInstance P S
    obtain ⟨A'', _, φ', hA'', hg'', h'⟩ := exists_base A' hA' hg' (B ⧸ Ideal.span {t})
    have : IsProper A'.hom := hA'.proper
    obtain ⟨S'', m', hm'⟩ := hB B (B ⧸ Ideal.span {t}) A'.left A''.left A'.hom A''.hom φ' h' inferInstance P S'
    refine ⟨OSys A'.hom S', m, OSys A''.hom S'', m', fun y => ?_⟩
    have b2 := (low A'' hA'' S'').1
    obtain ⟨d, rfl⟩ := b2.2 y
    obtain ⟨c, hc⟩ := hT B A' g hA' hg' t ht A''.left A''.hom φ' h' d
    refine ⟨(resSys A'.hom S').pull1 c, ?_⟩
    obtain ⟨d', hd'⟩ := b2.2 (m'.coef.pull1 ((resSys A'.hom S').pull1 c))
    have e := (existsUnique_isPullO h'.w c).unique hc (hm' c d' hd'.symm)
    rw [e, hd']
end GlobalTheory.CompanionTheory.Hodge.FirstCohomologyVectorBundle
