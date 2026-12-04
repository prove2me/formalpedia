-- Prove2me | solution 1 for PositivityTheory.Xgn.torsion_field_of_definition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:05:49.188215+00:00
-- url     : https://prove2.me/submissions/695c23cb-a35f-4505-9696-8682c0c1b44a

import Mathlib
import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_82.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObject
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
import Definitions.hex_c1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPrincipalDim
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_bc.hex_ac.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorsionFieldOfDefinition
import Theorems.hex_c2.hex_8e.Thm_PositivityTheory_Xgn_TorsionFieldOfDefinition_exists_field_scheme
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_GrpTangent_isFinite_torsion
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_5a.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_inv
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_98.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_inv
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.Xgn.TorsionFieldOfDefinition
end PositivityTheory.Xgn.TorsionFieldOfDefinition
private theorem comp_mulN_lemma {S : Scheme} {G : Over S} [GrpObj G] {X : Over S} (x : X ⟶ G) (n : ℕ) :
    x ≫ mulN G n = x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Hom.one_def]
    show x ≫ (toUnit G ≫ η) = _
    rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
  | succ k ih =>
    rw [pow_succ, Hom.mul_def, ← ih]
    show x ≫ (CartesianMonoidalCategory.lift (mulN G k) (𝟙 G) ≫ μ) = _
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (P : Out.PolAV (Sp L)) (n : ℕ), 0 < n → ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F) (e : L →+* F), (∀ x, ((e x : F) : ℂ) = σ x) ∧ ∀ x : Over.mk (spMap σ) ⟶ P.A, x ^ n = 1 → ∃ y : Sp F ⟶ P.A.left, y ≫ P.A.hom = spMap e ∧ spMap (algebraMap F ℂ) ≫ y = x.left := by
  intro L _ _ σ P n hn
  haveI := P.isAb.comm
  haveI := P.isAb.smooth
  haveI := P.isAb.proper
  have hu : IsUnit ((n : ℕ) : Γ(Sp L, ⊤)) := by
    have h0 : IsUnit ((n : ℕ) : L) := (Nat.cast_ne_zero.mpr hn.ne').isUnit
    have h1 := h0.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom
    rwa [map_natCast] at h1
  haveI hfin : IsFinite (torsion P.A n).hom := GlobalTheory.GrpTangent.isFinite_torsion P.A hu
  obtain ⟨F, hF, e, he, hlift⟩ :=
    PositivityTheory.Xgn.TorsionFieldOfDefinition.exists_field_scheme L σ (torsion P.A n).left (torsion P.A n).hom
  refine ⟨F, hF, e, he, fun x hx => ?_⟩
  have hx' : x ≫ mulN P.A n = (toUnit _ ≫ η : Over.mk (spMap σ) ⟶ P.A) := by
    rw [comp_mulN_lemma, hx, Hom.one_def]
  let t : Over.mk (spMap σ) ⟶ torsion P.A n := pullback.lift x (toUnit _) hx'
  obtain ⟨y, hy1, hy2⟩ := hlift t.left (Over.w t)
  refine ⟨y ≫ (torsion.ι P.A n).left, ?_, ?_⟩
  · rw [Category.assoc, Over.w (torsion.ι P.A n), hy1]
  · rw [← Category.assoc, hy2, ← Over.comp_left]
    congr 1
    exact pullback.lift_fst _ _ _
end PositivityTheory.Xgn
