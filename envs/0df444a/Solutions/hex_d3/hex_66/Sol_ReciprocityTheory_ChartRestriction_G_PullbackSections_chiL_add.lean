-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.chiL_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:00:38.944405+00:00
-- url     : https://prove2.me/submissions/7be14bbf-4430-4916-84fa-00f5d6f9ccfc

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
import Theorems.hex_1b.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_hermForm_swap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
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
theorem _root_.solution {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom} (W : UnfAt U k x) (Wu : UnitAt W)
    (a b : (W.F.Di (W.ik k)).La) :
    Wu.χl (W.Pm (a + b)) = Wu.χl (W.Pm a) * Wu.χl (W.Pm b) * (-1 : ℂ) ^ ((W.F.Di (W.ik k)).EF a b) := by
  obtain ⟨j, hj⟩ := Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun.exists_chart _ Xo.univ.t.PP.isLB
    ((W.F.ex (W.ik k) W.Pm 0).left cpt)
  have h0 : ⊤ ≤ (W.F.ex (W.ik k) W.Pm 0).left ⁻¹ᵁ Xo.univ.t.PP.L.U j := top_le_of_mem hj
  have hc : ∀ v, ⊤ ≤ (W.F.ex (W.ik k) W.Pm (W.Pm v)).left ⁻¹ᵁ Xo.univ.t.PP.L.U j := by
    intro v
    rw [(W.F.ex_ker _ _ W.per _).2 ⟨v, rfl⟩]
    rw [(W.F.ex_ker _ _ W.per _).2 ⟨0, map_zero _⟩] at h0
    exact h0
  have hab : W.Pm (a + b) = W.Pm a + W.Pm b := map_add _ _ _
  have E1 := ((Wu.c6 (a + b) j 0).2 h0)
  have E2 := ((Wu.c6 a j 0).2 h0)
  have E3 := ((Wu.c6 b j (W.Pm a)).2 (hc a))
  have hF := Wu.c3 j (W.Pm a + W.Pm b) (by rw [← hab]; exact hc (a + b))
  rw [hab] at E1 ⊢
  simp only [hermForm_zero_left, mul_zero, zero_add] at E1 E2
  have key : Wu.χl (W.Pm a + W.Pm b) *
      Complex.exp (Real.pi / 2 * hermForm Wu.Hm (W.Pm a + W.Pm b) (W.Pm a + W.Pm b)) =
      Wu.χl (W.Pm a) * Wu.χl (W.Pm b) * Complex.exp (Real.pi / 2 * hermForm Wu.Hm (W.Pm a) (W.Pm a) +
        (Real.pi * hermForm Wu.Hm (W.Pm a) (W.Pm b) + Real.pi / 2 * hermForm Wu.Hm (W.Pm b) (W.Pm b))) := by
    apply mul_right_cancel₀ hF
    rw [Complex.exp_add]
    calc _ = Wu.fr j 0 := E1.symm
      _ = _ := by rw [E2, E3]; ring
  have hexp : (Real.pi / 2 * hermForm Wu.Hm (W.Pm a + W.Pm b) (W.Pm a + W.Pm b) : ℂ) +
      ((W.F.Di (W.ik k)).EF a b : ℂ) * (Real.pi * Complex.I) =
      Real.pi / 2 * hermForm Wu.Hm (W.Pm a) (W.Pm a) +
        (Real.pi * hermForm Wu.Hm (W.Pm a) (W.Pm b) + Real.pi / 2 * hermForm Wu.Hm (W.Pm b) (W.Pm b)) := by
    rw [hermForm_add_left, hermForm_add_right, hermForm_add_right,
      hermForm_swap Wu.herm (W.Pm a) (W.Pm b)]
    have hc1 := Wu.c1 a b
    apply Complex.ext <;> simp [Complex.star_def, Complex.conj_re, Complex.conj_im, hc1] <;> ring
  rw [show ((-1 : ℂ)) ^ ((W.F.Di (W.ik k)).EF a b) =
      Complex.exp (((W.F.Di (W.ik k)).EF a b : ℂ) * (Real.pi * Complex.I)) by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]]
  apply mul_right_cancel₀
    (Complex.exp_ne_zero (Real.pi / 2 * hermForm Wu.Hm (W.Pm a + W.Pm b) (W.Pm a + W.Pm b)))
  rw [key, ← hexp, Complex.exp_add]
  ring
end ReciprocityTheory.ChartRestriction.G.PullbackSections
