-- Prove2me | solution 1 for Formalism.L2.Pj.canon_eqs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:09.457131+00:00
-- url     : https://prove2.me/submissions/07144446-9e4c-49c0-8e4d-c7ccf657d448

import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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


section
noncomputable section
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
private theorem lev_eq_lemma {H : Host D.host.E} (l l' : Level H) (hM : l.M = l'.M) (hMb : l.Mb = l'.Mb)
    (hA : l.A = l'.A) : l = l' := by
  cases l
  cases l'
  simp only at hM hMb hA
  subst hM hMb hA
  rfl
private theorem fld_le_lemma_2 {O : Type} [CommRing O] (e : O →+* ℂ) (F F' : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] (eO : 𝓞 F ≃+* O) (eO' : 𝓞 F' ≃+* O) (hF : ∀ x : 𝓞 F, e (eO x) = ((x : F) : ℂ))
    (hF' : ∀ x : 𝓞 F', e (eO' x) = ((x : F') : ℂ)) : F ≤ F' := by
  haveI : NumberField F := ⟨⟩
  intro z hz
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (⟨z, hz⟩ : F)
  have key : ∀ t : 𝓞 F, ((t : F) : ℂ) ∈ F' := fun t => by
    have h1 := hF' (eO'.symm (eO t))
    rw [RingEquiv.apply_symm_apply, hF t] at h1
    rw [h1]
    exact (eO'.symm (eO t) : F').2
  have hz' : z = ((a : F) : ℂ) / ((b : F) : ℂ) := by
    have h2 := congrArg (fun w : F => (w : ℂ)) hab
    simpa using h2.symm
  rw [hz']
  exact F'.div_mem (key a) (key b)
private theorem par_eqs_lemma_3 (Q Q' : Par D) (hH : Q.H = Q'.H) (hM : Q.l.M = Q'.l.M) (hA : Q.l.A = Q'.l.A)
    (hMb : Q.l.Mb = Q'.l.Mb)
    (hF : ∀ x : 𝓞 Q.c.F, D.what₂.embLL (D.what₂.OtoLL (Q.eO x)) = ((x : Q.c.F) : ℂ))
    (hF' : ∀ x : 𝓞 Q'.c.F, D.what₂.embLL (D.what₂.OtoLL (Q'.eO x)) = ((x : Q'.c.F) : ℂ)) :
    Q.H = Q'.H ∧ HEq Q.l Q'.l ∧ HEq Q.c Q'.c ∧ HEq Q.eO Q'.eO := by
  obtain ⟨H, l, c, Dw, Xo, eO⟩ := Q
  obtain ⟨H', l', c', Dw', Xo', eO'⟩ := Q'
  simp only at hH hM hA hMb hF hF' ⊢
  subst hH
  have hl := lev_eq_lemma l l' hM hMb hA
  subst hl
  have hFF : c.F = c'.F := by
    haveI := c.fin
    haveI := c'.fin
    exact le_antisymm (fld_le_lemma_2 (D.what₂.embLL.comp D.what₂.OtoLL) _ _ eO eO' hF hF')
      (fld_le_lemma_2 (D.what₂.embLL.comp D.what₂.OtoLL) _ _ eO' eO hF' hF)
  obtain ⟨F, fin, cj, zm, le⟩ := c
  obtain ⟨F', fin', cj', zm', le'⟩ := c'
  simp only at hFF hF hF'
  subst hFF
  refine ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq ?_⟩
  have inj : ∀ y y' : D.what₂.O, D.what₂.embLL (D.what₂.OtoLL y) = D.what₂.embLL (D.what₂.OtoLL y') → y = y' := by
    intro y y' hy
    obtain ⟨x, rfl⟩ := eO.surjective y
    obtain ⟨x', rfl⟩ := eO.surjective y'
    rw [hF, hF] at hy
    rw [NumberField.RingOfIntegers.ext (Subtype.ext hy)]
  exact RingEquiv.ext fun x => inj _ _ (by rw [hF, hF'])
end Formalism.L2.Pj
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {T T' : Core D} (h : LawsM T) (h' : LawsM T') (hc : T.Q.Canon) (hc' : T'.Q.Canon)
    (hb : T.pb = T'.pb) (j : ℕ) (hj : InR D j) :
    T.Q.H = T'.Q.H ∧ HEq T.Q.l T'.Q.l ∧ HEq T.Q.c T'.Q.c ∧ HEq (T.Q.Dw j) (T'.Q.Dw j) ∧
      HEq T.Q.eO T'.Q.eO := by
  have hp := h.pins
  have hp' := h'.pins
  unfold Par.Pins Par.PinLevel Par.PinField at hp hp'
  unfold Par.Canon at hc hc'
  have hH : T.Q.H = T'.Q.H := hc.1.trans hc'.1.symm
  have hMb : T.Q.l.Mb = T'.Q.l.Mb := by rw [h.half.2, h'.half.2, hb]
  obtain ⟨r1, r2, r3, r4⟩ := par_eqs_lemma_3 T.Q T'.Q hH (hp.2.1.1.trans hp'.2.1.1.symm)
    (hp.2.1.2.trans hp'.2.1.2.symm) hMb hp.2.2.1 hp'.2.2.1
  refine ⟨r1, r2, r3, ?_, r4⟩
  obtain ⟨_, _, e1⟩ := hc.2 j hj
  obtain ⟨_, _, e2⟩ := hc'.2 j hj
  exact e1.trans e2.symm
end Formalism.L2.Pj
