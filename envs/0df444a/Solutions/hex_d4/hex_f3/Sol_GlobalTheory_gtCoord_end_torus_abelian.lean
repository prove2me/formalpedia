-- Prove2me | solution 1 for GlobalTheory.gtCoord_end_torus_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:04:06.073607+00:00
-- url     : https://prove2.me/submissions/bda18c48-eb72-40cd-a4f8-a1caa4894023

import Mathlib
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SplitTorusHomPullbackLocalTrivial
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_EndTorus_connectedSpace_thickening
import Theorems.hex_f7.hex_86.Thm_GlobalTheory_EndTorus_torusEndOf_iff_appTop
import Theorems.hex_36.hex_e6.Thm_GlobalTheory_EndTorus_isMonHom_of_mono
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_95.hex_ff.Thm_GlobalTheory_FlatQuotient_epi_of_flat_surjective
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_FlatQuotient_exists_desc
import Theorems.hex_6f.hex_c4.Thm_GlobalTheory_SplitTorusHom_charUnit_injective
import Theorems.hex_53.hex_30.Thm_GlobalTheory_SplitTorusHom_exists_addMonoidHom
import Theorems.hex_91.hex_e0.Thm_GlobalTheory_splitTorus_hom_abelian_eq_one
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory
open EndTorus
namespace GlobalTheory
theorem _root_.solution : LL → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R), AdmBase R I → ∀ (D : DegPre R) (e : ℕ) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G) (a : thickObj R I e G ⟶ thickObj R I e G), IsMonHom a → (∃! h : D.X →+ D.X, ∃ t, TorusEndOf D.X h t ∧ g.i ≫ a = t ≫ g.i) ∧ ∃! b : thickObj R I e D.P.A ⟶ thickObj R I e D.P.A, IsMonHom b ∧ a ≫ g.q = g.q ≫ b := by
  intro _ R _ _ I hR D e G _ _ g a ha
  obtain ⟨hN, -, -, hC⟩ := hR
  have := connectedSpace_thickening I e
  have := g.q_hom
  have := g.i_hom
  have := g.q_flat
  have := g.q_surj
  have := g.q_affine
  have hk := g.isKernel
  have : IsProper D.P.A.hom := D.P.isAb.proper
  have hB : IsAbelianScheme (thickObj R I e D.P.A) :=
    { comm := inferInstance
      smooth := by have := D.P.isAb.smooth; show Smooth (pullback.snd _ _); infer_instance
      proper := by show IsProper (pullback.snd _ _); infer_instance
      geomConnected := by
        have := D.P.isAb.geomConnected
        show GeometricallyConnected (pullback.snd _ _)
        infer_instance }
  have h1 : g.i ≫ a ≫ g.q = toUnit _ ≫ η[thickObj R I e D.P.A] :=
    (splitTorus_hom_abelian_eq_one _ D.X _ hB (g.i ≫ a ≫ g.q) inferInstance).trans (Hom.one_def)
  have : Mono g.i := by
    have : Mono (η[thickObj R I e D.P.A]) := ⟨fun _ _ _ => toUnit_unique _ _⟩
    exact (MorphismProperty.monomorphisms _).of_isPullback hk.flip (.infer_property _)
  constructor
  · let t := hk.lift (g.i ≫ a) (toUnit _) (by rw [Category.assoc, h1])
    have ht : t ≫ g.i = g.i ≫ a := hk.lift_fst _ _ _
    have : IsMonHom (t ≫ g.i) := ht ▸ inferInstance
    have : IsMonHom t := isMonHom_of_mono t g.i
    obtain ⟨h, hh⟩ := SplitTorusHom.exists_addMonoidHom t
    refine ⟨h, ⟨t, (torusEndOf_iff_appTop _ _).2 hh, ht.symm⟩, ?_⟩
    rintro h' ⟨t', h₁, h₂⟩
    obtain rfl : t' = t := by rw [← cancel_mono g.i, ht, h₂]
    ext χ
    exact SplitTorusHom.charUnit_injective (S := Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))
      (((torusEndOf_iff_appTop _ _).1 h₁ χ).symm.trans (hh χ))
  · obtain ⟨b, hb, hq⟩ := FlatQuotient.exists_desc g.q g.i (a ≫ g.q) hk h1
    have := FlatQuotient.epi_of_flat_surjective g.q
    refine ⟨b, ⟨hb, hq.symm⟩, ?_⟩
    rintro b' ⟨-, h⟩
    rw [← cancel_epi g.q, ← h, hq]
end GlobalTheory
