-- Prove2me | solution 1 for GlobalTheory.ZH.TestMap.nonempty_tMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:41:14.604699+00:00
-- url     : https://prove2.me/submissions/d9e8f8aa-3966-44d8-93ed-1e4a31752600

import Mathlib
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZeroStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTestModelToClosure
import Theorems.hex_83.hex_b8.Thm_GlobalTheory_ZH_TestMap_dense_pts
import Theorems.hex_c4.hex_f9.Thm_GlobalTheory_ZH_TestMap_ext_of_pts
import Theorems.hex_92.hex_10.Thm_GlobalTheory_ZH_TestMap_crd_comb
import Theorems.hex_fd.hex_d2.Thm_GlobalTheory_ZH_TestMap_denseRange_spMap
import Theorems.hex_aa.hex_7b.Thm_GlobalTheory_ZH_TestMap_toG_over
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_18.hex_d5.Thm_GlobalTheory_ZH_TestMap_iSup_comb_eq_top
import Theorems.hex_ef.hex_a5.Thm_GlobalTheory_ZH_TestMap_le_preimage_yV
import Theorems.hex_0a.hex_04.Thm_GlobalTheory_ZH_TestMap_exists_change
import Theorems.hex_eb.hex_64.Thm_GlobalTheory_ZH_TestMap_genMap_fst
import Theorems.hex_42.hex_c7.Thm_GlobalTheory_ZH_TestMap_genMap_snd
import Theorems.hex_4e.hex_70.Thm_GlobalTheory_ZH_TestMap_genMap_over
import Theorems.hex_01.hex_f4.Thm_GlobalTheory_ZH_TestMap_ptA_over
import Theorems.hex_47.hex_cd.Thm_GlobalTheory_ZH_TestMap_crd_match
import Theorems.hex_83.hex_ec.Thm_GlobalTheory_ZH_TestMap_dense_toG
import Theorems.hex_84.hex_f5.Thm_GlobalTheory_T_exists_factor_closedImmersion_dense_points
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_ZH_RatModel_gPt_specializes
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestMap
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
namespace GlobalTheory.ZH.TestMap
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), BaseFacts S M U₀ EE → ∀ (Q : Clos ρ M U₀ EE) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p) (t : ρ.GeoTest p y₀) (c : Q.Fac y t.u), S.Big → Nonempty (Q.TMap t c) := by
  intro hL o Ω _ _ _ _ S ρ M U₀ EE hB Q p _ y y₀ t c hS
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1 (Q.cover.ge (Set.mem_univ (y (cPt p))))
  obtain ⟨hb, m, hm, hme⟩ := exists_change c hB.ee hl
  haveI := smooth t
  haveI : IsReduced t.u.G.left := GlobalTheory.isReduced_of_smooth_of_isReduced t.u.G.hom
  obtain ⟨yW, hyW⟩ : ∃ yW : Sp t.u.V ⟶ (Q.W l).toScheme, yW ≫ (Q.W l).ι = c.yV :=
    ⟨IsOpenImmersion.lift _ _ (by
      rw [Scheme.Opens.range_ι]
      exact (top_le_preimage_iff _ _).1 (le_preimage_yV c hl)), IsOpenImmersion.lift_fac _ _ _⟩
  have hx : ∀ a : t.u.PtC, ∃ x : Sp (PadicAlgCl p) ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme,
      x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι = ptA c a ≫ Q.a₀ := fun a =>
    ⟨IsOpenImmersion.lift _ _ (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      change Q.P.hom _ ∈ Q.W l
      rw [← Scheme.Hom.comp_apply, ptA_over]
      exact (RatModel.gPt_specializes (y := y) rfl _).mem_open (Q.W l).isOpen hl),
      IsOpenImmersion.lift_fac _ _ _⟩
  choose x hx using hx
  obtain ⟨f, hf, hfx, hfc⟩ := GlobalTheory.T.exists_factor_closedImmersion_dense_points Γ(M.Z, Q.W l) _ t.u.G.left ((Q.P.hom ∣_ Q.W l) ≫ (Q.aff l).isoSpec.hom)
    ((t.u.G.hom ≫ yW) ≫ (Q.aff l).isoSpec.hom) _ (t.u.H S.N) S.J (Q.σ l) (fun i => comb t.u.G.hom t.σ (m i))
    (pull_isLB Q.isLB _) t.mod.isLB (Q.imm l) (iSup_comb_eq_top t hL hS hb hm) (PadicAlgCl p) t.u.PtC t.u.toG x
    dense_toG (fun a => ⟨by
      have : x a ≫ (Q.P.hom ∣_ Q.W l) = t.u.toG a ≫ t.u.G.hom ≫ yW := by
        rw [← cancel_mono (Q.W l).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hx, ptA_over,
          Category.assoc, Category.assoc, hyW, ← Category.assoc, toG_over, Category.assoc, c.fac]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Q.aff l).isoSpec.hom) this).trans
        (Category.assoc _ _ _)), crd_match c hL hB.ee hl hme a _ (hx a)⟩)
  have hf' : f ≫ (Q.P.hom ∣_ Q.W l) = t.u.G.hom ≫ yW :=
    (cancel_mono (Q.aff l).isoSpec.hom).1 ((Category.assoc _ _ _).trans hf)
  have hover : f ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = t.u.G.hom ≫ c.yV := by
    rw [← morphismRestrict_ι, ← Category.assoc, hf', Category.assoc, hyW]
  refine ⟨⟨l, hl, m, hm, hme, f, hover, genMap c, genMap_fst c, genMap_snd c, ?_,
    fun R _ _ ψ z w hz hw => hfc R z _ (crd_comb m hz hw)⟩⟩
  haveI := Q.proper
  haveI : IsReduced (pullback t.u.G.hom (jK t.u.V)) := GlobalTheory.isReduced_of_smooth_of_isReduced (pullback.snd _ _)
  refine ext_of_pts Q.P.hom ?_ _ (dense_pts (pullback.snd t.u.G.hom (jK t.u.V)) _
    (denseRange_spMap (algebraMap _ (PadicAlgCl p)).injective)) fun a => ?_
  · rw [genMap_over, c.yK_fac, Category.assoc, Category.assoc, hover, pullback.condition_assoc]
  · let a' : t.u.PtC := Over.homMk a.1 a.2
    have h1 : (a.1 ≫ pullback.fst _ _) ≫ f = x a' := hfx a'
    have h2 : x a' ≫ _ = (a.1 ≫ genMap c) ≫ Q.a₀ := hx a'
    rw [← Category.assoc, ← h2, ← h1, Category.assoc, Category.assoc]
end GlobalTheory.ZH.TestMap
