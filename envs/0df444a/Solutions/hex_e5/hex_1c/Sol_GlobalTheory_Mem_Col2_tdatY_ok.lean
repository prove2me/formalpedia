-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.tdatY_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:12:16.473825+00:00
-- url     : https://prove2.me/submissions/6aaf1b85-2801-415a-baad-7008ac6d5a57

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_12.hex_83.Thm_GlobalTheory_Mem_Col2_stepY_gam
import Theorems.hex_0f.hex_12.Thm_P2M_GlobalTheory_Mem_Col2_PtY_ext__454b9024bdd1
import Theorems.hex_df.hex_62.Thm_GlobalTheory_Mem_Col2_PtY_mv_dia
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2c.hex_f0.Thm_Formalism_L2_Col_DecoSet_dia_mul
import Theorems.hex_3d.hex_fc.Thm_Formalism_L2_Col_DecoSet_dia_one
import Theorems.hex_a9.hex_6d.Thm_Formalism_L2_Col_Deco_N_act
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_N_le_Lsh
import Theorems.hex_99.hex_5a.Thm_Formalism_L2_Col_Deco_Ok_conj_smul_dnN_mem
import Theorems.hex_2e.hex_66.Thm_Formalism_L2_Col_Deco_Ok_smul_mem_kerAt
import Theorems.hex_29.hex_d7.Thm_Formalism_L2_Col_inv_smul_mem
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop) (T : ℕ)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hP : ∀ P : ST, conjPrime₂ P.1 ≠ P.1) (hT : ∀ P : ST, (T : 𝓞 X.E) ∈ P.1.asIdeal ∧ (T : 𝓞 X.E) ∉ P.1.asIdeal ^ 2) :
    (tdatY ST T y β Λ Θ pref).Ok T where
  N_lat _ p := p.1.1.deco.2.lat
  dnN_lat _ p P := (p.1.1.deco.2.dnN_spec P (hP P)).1
  ker_lat _ p P := by
    have hd := p.1.1.deco.2
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.1.ne_bot
    refine lattice_of_smul hd.lat hd.Lsh_lattice (Submodule.span_le.2 fun x hx => hx.1) hr0 fun x hx => ?_
    exact Submodule.subset_span ⟨Submodule.smul_mem _ r (hd.N_le_Lsh hx), ((hd.mem_kerAt P _).1 (hd.smul_mem_kerAt P hr hx)).2⟩
  f_add _ p P x hx z hz := p.1.1.deco.2.f_add P x (le_locP _ _ hx) z (le_locP _ _ hz)
  f_smul _ p P a x hx := p.1.1.deco.2.f_smul P a x (le_locP _ _ hx)
  f_ne _ p P := p.1.1.deco.2.f_ne P
  N_act b g p x := by
    rw [stepY_gam]
    show _ ∈ Formalism.HermitianLatticesTheory.gmap g.1.1 p.1.1.deco.1.N ↔ _
    rw [mem_gmap, LinearEquiv.symm_apply_apply]
    rfl
  f_act b g p P x := by
    rw [stepY_gam]
    show p.1.1.deco.1.f P (g.1.1.symm _) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  te_mem _ p P e he h1 := by
    have hd := p.1.1.deco.2
    have he' : e ∈ p.1.1.deco.1.N := he
    have h1' : p.1.1.deco.1.f P e = 1 := h1
    refine ⟨(le_sup_left : p.1.1.deco.1.kerAt P ≤ p.1.1.deco.1.dnN P) (hd.smul_mem_kerAt P (hT P).1 he'), fun hm => ?_⟩
    obtain ⟨a, ha, r, hr, har⟩ := exists_inv_unif P.1 (hT P).1 (hT P).2
    obtain ⟨c, hc, hcP⟩ := exists_mem_notMem (hP P)
    have h2 : a • ((T : 𝓞 X.E) • e) ∈ p.1.1.deco.1.dnN P := inv_smul_mem ha hm
    have h3 := ((hd.mem_kerAt P _).1 (hd.conj_smul_dnN_mem P hc h2)).2
    have e1 : c • a • ((T : 𝓞 X.E) • e) = (c * r) • e := by
      rw [← algebraMap_smul X.E (T : 𝓞 X.E) e, smul_smul a, mul_comm a, har, algebraMap_smul, mul_smul]
    rw [e1, hd.f_smul P _ e (le_locP _ _ he'), h1', mul_one, Ideal.Quotient.eq_zero_iff_mem] at h3
    exact (P.1.isPrime.mem_or_mem h3).elim hcP hr
  dia_one b P p := by
    classical
    refine (PtY.mv_dia p P 1).trans (PtY.ext' ?_ rfl rfl)
    show DecoSet.dia (Pi.mulSingle P 1) p.1.1.deco = p.1.1.deco
    rw [Pi.mulSingle_one, DecoSet.dia_one]
  dia_mul b P a a' p := by
    classical
    show p.mv (DecoSet.dia1 P (a * a') p.1.1.deco) =
      (p.mv (DecoSet.dia1 P a' p.1.1.deco)).mv (DecoSet.dia1 P a (p.mv (DecoSet.dia1 P a' p.1.1.deco)).1.1.deco)
    rw [PtY.mv_dia, PtY.mv_dia, PtY.mv_dia]
    refine PtY.ext' ?_ rfl rfl
    show DecoSet.dia1 P (a * a') p.1.1.deco = DecoSet.dia1 P a (DecoSet.dia1 P a' p.1.1.deco)
    unfold DecoSet.dia1
    rw [Pi.mulSingle_mul, DecoSet.dia_mul]
  dia_act b P a g p := by
    refine (PtY.mv_dia (g • p) P a).trans ?_
    show _ = g • (p.mv (DecoSet.dia1 P a p.1.1.deco) : (stepY ST y β Λ Θ pref).D b)
    rw [PtY.mv_dia]
    rfl
  dia_N b P a p := by
    show (p.mv (DecoSet.dia1 P a p.1.1.deco)).1.1.deco.1.N = _
    rw [PtY.mv_dia]
    rfl
  dia_Lsh b P a p := by
    classical
    show (p.mv (DecoSet.dia1 P a p.1.1.deco)).1.1.deco.1.Lsh = p.1.1.deco.1.Lsh
    rw [PtY.mv_dia]
    show (p.1.1.deco.1.dia _).Lsh = _
    unfold Deco.Lsh Deco.L
    congr 2
    ext x
    simp [Deco.dia]
  dia_f b P a p x := by
    classical
    show (p.mv (DecoSet.dia1 P a p.1.1.deco)).1.1.deco.1.f P x = _
    rw [PtY.mv_dia]
    show ((Pi.mulSingle P a : DiaG X.E ST) P).1 * _ = _
    rw [Pi.mulSingle_eq_same]
    rfl
end GlobalTheory.Mem.Col2
