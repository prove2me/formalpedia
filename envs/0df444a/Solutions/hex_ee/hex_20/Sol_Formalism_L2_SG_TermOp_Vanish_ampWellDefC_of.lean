-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.ampWellDefC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:04.54024+00:00
-- url     : https://prove2.me/submissions/abeb1ff1-42af-43ef-893a-e515d845ffbc

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Theorems.hex_dd.hex_c5.Thm_Formalism_L2_SG_TermOp_Vanish_ratLink_unique
import Theorems.hex_33.hex_bf.Thm_Formalism_L2_SG_TermOp_Vanish_oo_rel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ab.hex_26.Thm_Formalism_L2_SG_TermOp_ratLink_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (hR : RatPt) (hN : NLamNinf) (hNf : NLamNfin) (hC : ChiTrivialC) (hK : NilradicalConjLevel)
    (hP : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), Formalism.L2.SG.PoincareInHH.Cut.PsiProd X u) :
    AmpWellDefC := by
  intro D X Y u u' _ ρ ρ' p q hpq Ωp Ωq hΩp hΩq _
  obtain ⟨n, hn, n', hn', hq⟩ := hpq
  have hnI : n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := by
    obtain ⟨⟨h, -⟩, -⟩ := hn
    exact h
  have hnI' : n' ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := by
    obtain ⟨⟨h, -⟩, -⟩ := hn'
    exact h
  obtain ⟨xn, hxn⟩ := hR D X n hnI
  obtain ⟨xn', hxn'⟩ := hR D X n' hnI'
  have hqpt : q.1.1 = xn * p.1.1 * xn' := by
    have h1 : RatLink X (xn * p.1.1 * xn') q.1.2 := by
      rw [hq]
      exact ratLink_mul X (ratLink_mul X hxn p.2.1) hxn'
    exact ratLink_unique X q.2.1 h1
  rw [hq] at hΩq
  have hOO := oo_rel hN hC Y ((Y.cs u).lam_mem ρ) ((Y.cs u').lam_mem ρ') p hn hn' hxn hxn' hΩp hΩq
  rw [← hqpt] at hOO
  obtain ⟨-, hKmul, hKinv, hchi, -⟩ := Y.hK
  obtain ⟨hk1, hc1, hN1⟩ := hK D X Y u ρ xn n hn hxn
  obtain ⟨hk2, hc2, hN2⟩ := hK D X Y u' ρ' xn' n' hn' hxn'
  have hPx := hP D X u xn (ratLink_mem X hxn) (hN D X u _ xn n hxn hn) (hNf D X u _ xn n hxn hn)
  have hPx' := hP D X u' xn' (ratLink_mem X hxn') (hN D X u' _ xn' n' hxn' hn') (hNf D X u' _ xn' n' hxn' hn')
  have hkq : kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) q.1.1 = ((((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * xn.2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)) * kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) p.1.1 * ((((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * xn'.2 * (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')) := by
    rw [hqpt]
    simp only [kOf, Prod.snd_mul]
    group
  rw [hkq, hOO]
  generalize ((((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * xn.2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)) = κ1 at hk1 hc1 hN1 ⊢
  generalize ((((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')⁻¹ * xn'.2 * (((Y.cs u').h ρ' : X.B.I.Gf) * X.xu u')) = κ2 at hk2 hc2 hN2 ⊢
  generalize kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) p.1.1 = k
  refine ⟨⟨fun hk => hKmul _ (hKmul _ hk1 _ hk) _ hk2, fun hk => ?_⟩, fun hk => ⟨?_, ?_⟩⟩
  · have e : k = κ1⁻¹ * (κ1 * k * κ2) * κ2⁻¹ := by group
    rw [e]
    exact hKmul _ (hKmul _ (hKinv _ hk1) _ hk) _ (hKinv _ hk2)
  · rw [hchi _ (hKmul _ hk1 _ hk) _ hk2, hchi _ hk1 _ hk, hc1, hc2, smul_smul]
    congr 1
    linear_combination (-(X.chi2 k) * (X.psiInfU u' xn'.1 * X.psiFinU u' xn'.2)) * hPx - (X.chi2 k) * hPx'
  · rw [mul_assoc κ1 k κ2, (hN1 _ (hKmul _ hk _ hk2)).1, (hN2 _ hk).2, smul_smul]
    congr 1
    linear_combination (-(chiN X k) * (X.psiInfU u' xn'.1 * X.psiFinU u' xn'.2)) * hPx - (chiN X k) * hPx'
end Formalism.L2.SG.TermOp.Vanish
