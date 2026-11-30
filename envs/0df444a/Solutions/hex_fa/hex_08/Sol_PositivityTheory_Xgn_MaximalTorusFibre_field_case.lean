-- Prove2me | solution 1 for PositivityTheory.Xgn.MaximalTorusFibre.field_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:50:58.140406+00:00
-- url     : https://prove2.me/submissions/731397e2-f7a7-4dc5-bb4d-f74ff6cca75c

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_4d.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MaximalTorusInFibre
import Theorems.hex_2e.hex_47.Thm_PositivityTheory_Xgn_MaximalTorusFibre_pt_inj
import Theorems.hex_b7.hex_77.Thm_PositivityTheory_Xgn_MaximalTorusFibre_pt_surj
import Theorems.hex_ff.hex_b5.Thm_PositivityTheory_Xgn_MaximalTorusFibre_exists_char
import Theorems.hex_85.hex_91.Thm_PositivityTheory_Xgn_MaximalTorusFibre_surj_of_inj
import Theorems.hex_2b.hex_4f.Thm_PositivityTheory_Xgn_MaximalTorusFibre_inj_of_surj
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_82.hex_6f.Thm_GlobalTheory_splitTorus_hom_proper_trivial_field
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MaximalTorusFibre
open GlobalTheory.TorusToProper ReciprocityTheory.ChartRestriction.G.Out.GtBCPf ReciprocityTheory.ChartRestriction.G.Out.PullGtPf
variable {K : Type} [Field K] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
namespace PositivityTheory.Xgn.MaximalTorusFibre
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X] {G : Over (Sp K)} [GrpObj G]
    (v : splitTorus (Sp K) X ⟶ G) [IsMonHom v]
    (hv : ∀ (A : Type) [CommRing A] [Algebra K A] (t : sp K A ⟶ splitTorus (Sp K) X), t ≫ v = 1 → t = 1)
    (τ : TorusExtension G) (hr : letI := τ.addCommGroup; Module.finrank ℤ τ.X ≤ Module.finrank ℤ X)
    (A : Type) [CommRing A] [Algebra K A] (p : sp K A ⟶ G) :
    letI := τ.grpB; p ≫ τ.q = 1 ↔ ∃ t : sp K A ⟶ splitTorus (Sp K) X, t ≫ v = p := by
  letI := τ.addCommGroup
  haveI := τ.free
  haveI := τ.finite
  letI := τ.grpB
  haveI := τ.q_hom
  haveI := τ.i_hom
  haveI : IsProper τ.B.hom := τ.isAbelian.proper
  have hvq : v ≫ τ.q = toUnit _ ≫ η :=
    GlobalTheory.splitTorus_hom_proper_trivial_field K X τ.B (v ≫ τ.q) inferInstance
  let w := τ.isKernel.lift v (toUnit _) hvq
  have hwv : w ≫ τ.i = v := τ.isKernel.lift_fst _ _ _
  haveI : Mono τ.i := τ.isKernel.mono_fst_of_mono
  have hw1 : (1 : sp K K ⟶ _) ≫ w = 1 := by
    apply (cancel_mono τ.i).mp
    rw [Category.assoc, hwv, MonObj.one_comp, MonObj.one_comp]
  obtain ⟨φ, hφ⟩ := exists_char w hw1
  have hsurj : Function.Surjective φ := by
    apply surj_of_inj (K := K) φ
    intro R _ _ θ hθ
    apply pt_inj (K := K) (X := X) R
    rw [map_one]
    apply hv R
    rw [← hwv, ← Category.assoc, hφ, hθ, map_one, MonObj.one_comp]
  have hinj := inj_of_surj φ hsurj hr
  constructor
  · intro hp
    let s := τ.isKernel.lift p (toUnit _) hp
    have hs : s ≫ τ.i = p := τ.isKernel.lift_fst _ _ _
    obtain ⟨σ, hσ⟩ := pt_surj (K := K) (X := τ.X) A s
    let e : τ.X ≃+ X := AddEquiv.ofBijective φ ⟨hinj, hsurj⟩
    have he : ∀ y, e.symm (φ y) = y := fun y => e.symm_apply_apply y
    refine ⟨pt K X A (σ.comp (AddMonoidHom.toMultiplicative (e.symm : X →+ τ.X))), ?_⟩
    have hcomp : (σ.comp (AddMonoidHom.toMultiplicative (e.symm : X →+ τ.X))).comp
        (AddMonoidHom.toMultiplicative φ) = σ := by
      ext y
      simp [he]
    rw [← hwv, ← Category.assoc, hφ, hcomp, hσ, hs]
  · rintro ⟨t, rfl⟩
    rw [Category.assoc, hvq]
    exact MonObj.comp_one t
end PositivityTheory.Xgn.MaximalTorusFibre
