-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.herm_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:00:39.737142+00:00
-- url     : https://prove2.me/submissions/0278220e-7381-4411-8b5c-84b0a00755ed

import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_af.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_Semichar
import Definitions.hex_16.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameA
import Definitions.hex_49.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameB
import Definitions.hex_44.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnHolFamOfHolTo
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_cd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PPSemichar
import Theorems.hex_d6.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_hermForm_zero_left
import Theorems.hex_0f.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_hermForm_add_left
import Theorems.hex_f4.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_hermForm_add_right
import Theorems.hex_39.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_hermForm_smul_left
import Theorems.hex_71.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_hermForm_real_smul_right
import Theorems.hex_57.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_mulTy_zero
import Theorems.hex_89.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_mulTy_add
import Theorems.hex_b2.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_mulTy_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj MonObj
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution {D : Datum H} {g : ℕ} {ty : Fin g → E →+* ℂ} {P : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty P)
    {Hm : Matrix (Fin g) (Fin g) ℂ} (hIm : ∀ x y, (hermForm Hm (P x) (P y)).im = D.EF x y) (a : 𝓞 E)
    (z w : Fin g → ℂ) : hermForm Hm (mulTy ty a z) w = hermForm Hm z (mulTy ty (H.bar a) w) := by
  obtain ⟨hsm, -, -, hspan, -⟩ := hP
  have hA : ∀ x, P (a • x) = mulTy ty a (P x) := fun x => funext fun i => by rw [hsm]; rfl
  have hB : ∀ x, P (H.bar a • x) = mulTy ty (H.bar a) (P x) := fun x => funext fun i => by rw [hsm]; rfl
  have hsr : ∀ (t : ℝ) (v : Fin g → ℂ), t • v = (t : ℂ) • v := fun t v => by
    ext i
    simp [Complex.real_smul]

  have step1 : ∀ y v, (hermForm Hm (mulTy ty a v) (P y)).im =
      (hermForm Hm v (mulTy ty (H.bar a) (P y))).im := by
    intro y
    let S : Submodule ℝ (Fin g → ℂ) :=
      { carrier := {v | (hermForm Hm (mulTy ty a v) (P y)).im =
          (hermForm Hm v (mulTy ty (H.bar a) (P y))).im}
        add_mem' := by
          intro v v' hv hv'
          simp only [Set.mem_setOf_eq] at *
          rw [mulTy_add, hermForm_add_left, hermForm_add_left, Complex.add_im, Complex.add_im, hv, hv']
        zero_mem' := by
          simp only [Set.mem_setOf_eq, mulTy_zero, hermForm_zero_left]
        smul_mem' := by
          intro t v hv
          simp only [Set.mem_setOf_eq] at *
          rw [hsr, mulTy_smul, hermForm_smul_left, hermForm_smul_left, Complex.im_ofReal_mul,
            Complex.im_ofReal_mul, hv] }
    have hle : Submodule.span ℝ (Set.range P) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      show (hermForm Hm (mulTy ty a (P x)) (P y)).im = (hermForm Hm (P x) (mulTy ty (H.bar a) (P y))).im
      rw [← hA, ← hB, hIm, hIm, D.adj]
    rw [hspan] at hle
    exact fun v => hle Submodule.mem_top
  have key : ∀ u v, (hermForm Hm (mulTy ty a u) v).im = (hermForm Hm u (mulTy ty (H.bar a) v)).im := by
    intro u
    let S : Submodule ℝ (Fin g → ℂ) :=
      { carrier := {v | (hermForm Hm (mulTy ty a u) v).im = (hermForm Hm u (mulTy ty (H.bar a) v)).im}
        add_mem' := by
          intro v v' hv hv'
          simp only [Set.mem_setOf_eq] at *
          rw [mulTy_add, hermForm_add_right, hermForm_add_right, Complex.add_im, Complex.add_im, hv, hv']
        zero_mem' := by
          simp only [Set.mem_setOf_eq, mulTy_zero]
          unfold hermForm
          simp
        smul_mem' := by
          intro t v hv
          simp only [Set.mem_setOf_eq] at *
          rw [hsr, mulTy_smul, hermForm_real_smul_right, hermForm_real_smul_right, Complex.im_ofReal_mul,
            Complex.im_ofReal_mul, hv] }
    have hle : Submodule.span ℝ (Set.range P) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact step1 y u
    rw [hspan] at hle
    exact fun v => hle Submodule.mem_top
  have hI : ∀ u v, (hermForm Hm u v).re = (hermForm Hm (Complex.I • u) v).im := by
    intro u v
    rw [hermForm_smul_left]
    simp
  apply Complex.ext
  · rw [hI, hI, ← mulTy_smul]
    exact key _ _
  · exact key z w
end ReciprocityTheory.ChartRestriction.G.PullbackSections
