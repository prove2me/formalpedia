-- Prove2me | solution 1 for GlobalTheory.TorusQuotientGlue.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:45:42.868446+00:00
-- url     : https://prove2.me/submissions/52c4bb4c-2dc4-4d37-8dcd-1b619dcd9c6c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Definitions.hex_e9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosetsStatement
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Theorems.hex_ef.hex_43.Thm_GlobalTheory_TorusQuotientGlue_exists_quotient
import Theorems.hex_21.hex_82.Thm_GlobalTheory_TorusQuotientGlue_isSeparated_of_unit
import Theorems.hex_2c.hex_b3.Thm_GlobalTheory_TorusQuotientGlue_geometricallyConnected_of_comp
import Theorems.hex_1f.hex_51.Thm_GlobalTheory_GroupConn_connectedSpace_of_section
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_e0.hex_f4.Thm_GlobalTheory_T_locallyTrivial_torusQuotient_flat_surjective_cosets
import Theorems.hex_cf.hex_71.Thm_GlobalTheory_TorusQuotientLift_exists_quotient
import Theorems.hex_6e.hex_d7.Thm_GlobalTheory_grpObj_of_flat_coset_quotient
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_base
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique
import Theorems.hex_bb.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_dim
import Theorems.hex_35.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_H1_torsor_pullback
import Theorems.hex_ee.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_H1_torus_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientGlue
open GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.AffineThickening
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {i : splitTorus S X ⟶ G}
namespace GlobalTheory.TorusQuotientGlue
theorem _root_.solution : ∀ (k : Type) [Field k] (G : Over (Sp k)) [GrpObj G], SmConn G → ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (i : splitTorus (Sp k) X ⟶ G), IsMonHom i → (∀ x : G.left, ∃ V, x ∈ V ∧ GoodOpen i V) → ∃ (B : Over (Sp k)) (_ : GrpObj B) (q : G ⟶ B), IsQuot i q ∧ ∀ g, SmoothOfRelativeDimension g G.hom → ∃ a, SmoothOfRelativeDimension a B.hom ∧ g = a + Module.finrank ℤ X := by
  intro k _ G _ ⟨hcomm, hsm, _, hqc, hgc⟩ X _ _ _ i hi hc
  obtain ⟨B, q, H⟩ := exists_quotient hc
  have haff : IsAffineHom q.left := isAffineHom_of_forall_exists_isAffineOpen _ fun b => by
    obtain ⟨V, hb, hV, hg, -⟩ := H b
    exact ⟨V, hb, hV, hg.1⟩
  obtain ⟨hm, hf, hs, hsB, hfib⟩ := GlobalTheory.T.locallyTrivial_torusQuotient_flat_surjective_cosets _ X G B i q hi haff fun b => by
    obtain ⟨V, hb, hV, hg, h₁, h₂⟩ := H b
    exact ⟨V, hb, hV, h₁, h₂, hg.2⟩
  obtain ⟨_, hcB, hq, hker⟩ := GlobalTheory.grpObj_of_flat_coset_quotient _ G _ B i q hi hm hf hs inferInstance hfib
  have hsB := hsB hsm
  have hw : q.left ≫ B.hom = G.hom := Over.w q
  have : IsClosedImmersion (η[B]).left := isClosedImmersion_of_comp_eq_id (Y := Sp k) B.hom _ (Over.w _)
  have hgB : GeometricallyConnected B.hom := by
    have : GeometricallyConnected (q.left ≫ B.hom) := hw ▸ hgc
    exact geometricallyConnected_of_comp q.left B.hom
  have hqB : QuasiCompact B.hom := by
    have : CompactSpace G.left := (quasiCompact_iff_compactSpace G.hom).1 hqc
    have : CompactSpace B.left := q.left.surjective.compactSpace q.left.continuous
    exact (quasiCompact_iff_compactSpace B.hom).2 this
  refine ⟨B, _, q, ⟨hi, hq, hf, hs, haff, hker, hcB, hsB, isSeparated_of_unit B, hqB, hgB⟩, fun g dG => ?_⟩
  have : ConnectedSpace B.left := GroupConn.connectedSpace_of_section B.hom (η[B]).left (Over.w _)
  obtain ⟨y⟩ : Nonempty (Sp k) := inferInstance
  obtain ⟨a, dB⟩ := exists_dim_of_preconnected B.hom (eSec B y)
  refine ⟨a, dB, ?_⟩
  have : Smooth q.left := by
    refine MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ((H1.torsor_pullback i q hker).map (Over.forget _)).flip
      ⟨⟨‹_›, ‹_›⟩, inferInstanceAs (QuasiCompact q.left)⟩ ?_
    exact smooth_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) (H1.torus_dim _ X).smooth
  obtain ⟨m, W, hW, d₁⟩ := H1.exists_dim q.left (eSec G y)
  have g₂ : m = Module.finrank ℤ X := H1.dim_base (hker.map (Over.forget _)) d₁ (H1.torus_dim _ X) (eSec _ y)
    ((congrArg (fun k => k.left y ∈ W) (IsMonHom.one_hom i)).mpr hW)
  have d₂ : SmoothOfRelativeDimension (m + a) (W.ι ≫ G.hom) := by
    rw [← Over.w q, ← Category.assoc]; infer_instance
  have d₃ : SmoothOfRelativeDimension (0 + g) (W.ι ≫ G.hom) := inferInstance
  have := H1.dim_unique _ d₂ d₃ ⟨_, hW⟩
  omega
end GlobalTheory.TorusQuotientGlue
