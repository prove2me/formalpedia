-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.derivTop_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:14:45.668092+00:00
-- url     : https://prove2.me/submissions/23a22dc4-539c-441c-9462-b1c363953f3a

import Definitions.hex_4c.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_TopMain
import Definitions.hex_1a.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_DerCharBlkAtMirU
import Definitions.hex_b8.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_NabsDetScalar
import Theorems.hex_ee.hex_2f.Thm_PositivityTheory_RgUd_Form_U_Asm_gLEq_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_f7.hex_bf.Thm_PositivityTheory_RgUd_Form_U_Asm_atom_eq_self
import Theorems.hex_2f.hex_bc.Thm_PositivityTheory_RgUd_Form_U_Asm_atom_spec
import Theorems.hex_a2.hex_c0.Thm_PositivityTheory_RgUd_Form_U_Asm_cast_twKer
import Theorems.hex_59.hex_66.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_kills
import Theorems.hex_32.hex_4c.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_lvl
import Theorems.hex_be.hex_af.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_psd
import Theorems.hex_92.hex_a1.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_rad
import Theorems.hex_e1.hex_6c.Thm_PositivityTheory_RgUd_Form_U_Asm_derChar_def
import Theorems.hex_2b.hex_7e.Thm_PositivityTheory_RgUd_Form_U_Asm_derDict
import Theorems.hex_fa.hex_de.Thm_PositivityTheory_RgUd_Form_U_Asm_factor
import Theorems.hex_9d.hex_4d.Thm_PositivityTheory_RgUd_Form_U_Asm_lift
import Theorems.hex_90.hex_36.Thm_PositivityTheory_RgUd_Form_U_Asm_lvlChar_def
import Theorems.hex_20.hex_c7.Thm_PositivityTheory_RgUd_Form_U_Asm_mirEq_congr
import Theorems.hex_14.hex_f3.Thm_PositivityTheory_RgUd_Form_U_Asm_mir_act
import Theorems.hex_9d.hex_90.Thm_PositivityTheory_RgUd_Form_U_Asm_sub_iff_twKer
import Theorems.hex_d5.hex_61.Thm_PositivityTheory_RgUd_Form_U_Asm_top_core
import Theorems.hex_2c.hex_e1.Thm_PositivityTheory_RgUd_Form_U_Asm_twKer_derUnip_le
import Theorems.hex_81.hex_5c.Thm_PositivityTheory_RgUd_Form_U_Asm_twKer_mono
import Theorems.hex_81.hex_69.Thm_PositivityTheory_RgUd_Form_U_Asm_twisted_kernel_forms_nonvanishing
import Theorems.hex_b3.hex_82.Thm_PositivityTheory_RgUd_Form_U_Asm_unipB_le_colFix_one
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (hUA : UAtom k) (hUD : UDens k) (hUS : USplit k) (hUL : ULift k) (hUAd : UAdm k)
    (hTB : ThmB k) : DerivTop k := by
  intro ψ hψc hψ1 n h π hh1 hsm hirr hunit hnt hsub
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  obtain ⟨B, hBh, hBp, hBi⟩ := hunit
  have hB : IsInvForm π.ρ B := ⟨hBh, hBp, hBi⟩
  obtain ⟨q, hqs, hqk, hqe⟩ := derDict ψ n j π.ρ
  have hvan : ∀ n', n' < n → twKer π.ρ (derUnip k (n + (j + 1)) n') (derChar k ψ (n + (j + 1)) n') = ⊤ := by
    intro n' hn'
    have e : n + (j + 1) = n' + ((n + j - n') + 1) := by omega
    exact (cast_twKer ψ e π n').1 ((sub_iff_twKer ψ n' (n + j - n') (π.cast e)).1 (hsub n' _ e (by omega)))
  have hE1 : IsPsd (chain hUD hψc hψ1 π.ρ hsm B j) := chain_psd hUD hψc hψ1 π.ρ hsm B hB j (by omega)
  have hker : twKer π.ρ (derUnip k (n + (j + 1)) (n + (j + 1) - j)) (lvlChar k ψ (n + (j + 1)) (n + (j + 1) - j)) ≤
      LinearMap.ker q := by
    rw [hqk, lvlChar_def, derChar_def]
    exact twKer_derUnip_le ψ π.ρ (a := n + (j + 1) - j) (b := n) (x := n + (j + 1) - j - 1) (y := n)
      (by omega) (by omega) (by omega)
  have hE3 : ∀ v, chain hUD hψc hψ1 π.ρ hsm B j v v = 0 → v ∈ LinearMap.ker q :=
    fun v hv => hker (chain_rad hUD hψc hψ1 π.ρ hsm B hB j (by omega) v hv)
  have hq2 : twKer π.ρ (derUnip k (n + (j + 1)) n) (derChar k ψ (n + (j + 1)) n) ≤ LinearMap.ker q := by
    rw [hqk]
    exact le_rfl

  have hE24 : (∀ v ∈ LinearMap.ker q, ∀ w, chain hUD hψc hψ1 π.ρ hsm B j v w = 0) ∧
      ∀ (g : GL (Fin n) k) v w, chain hUD hψc hψ1 π.ρ hsm B j (π.ρ (blkAt k n (n + (j + 1)) (by omega) g) v)
        (π.ρ (blkAt k n (n + (j + 1)) (by omega) g) w) =
        ((nabs k (GeneralLinearGroup.det g) ^ (j : ℝ) : ℝ) : ℂ) * chain hUD hψc hψ1 π.ρ hsm B j v w := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      refine ⟨fun v hv w => ?_, fun g v w => ?_⟩
      · have hK := chain_kills hUD hψc hψ1 π.ρ hsm B hB j (by omega)
        have e1 : 0 + (j + 1) - j = 1 := by omega
        rw [e1] at hK
        refine hK v ?_ w
        have hle : twKer π.ρ (derUnip k (0 + (j + 1)) 0) (derChar k ψ (0 + (j + 1)) 0) ≤
            twKer π.ρ (derUnip k (0 + (j + 1)) 1) (lvlChar k ψ (0 + (j + 1)) 1) :=
          twKer_mono π.ρ _ _ (le_inf inf_le_left (inf_le_left.trans (unipB_le_colFix_one _))) fun u => rfl
        rw [hqk] at hv
        exact hle hv
      · have hg : g = 1 := by
          ext i
          exact Fin.elim0 i
        subst hg
        simp [nabs]
    · obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
      have hN2 : j + 2 ≤ n₀ + 1 + (j + 1) := by omega
      have h0 : ∀ v, chain hUD hψc hψ1 π.ρ hsm B (j + 1) v v = 0 := by
        by_contra hc
        push_neg at hc
        obtain ⟨n', hn', hne⟩ := twisted_kernel_forms_nonvanishing hUD hUA hψc hψ1 π.ρ hsm B hUS hB n₀ (j + 1) (by omega) hc
        exact hne (hvan n' (by omega))
      have hA := atom_eq_self hUD hUA hψc hψ1 π.ρ hsm B hUS hB j hN2 h0
      obtain ⟨-, -, -, hK, hG, -⟩ := atom_spec hUD hUA hψc hψ1 π.ρ hsm B j hN2
        (chain_lvl hUD hψc hψ1 π.ρ hsm B hB j hN2)
      rw [hA] at hK hG
      refine ⟨fun v hv w => ?_, fun g v w => ?_⟩
      · unfold DerKer at hK
        have e2 : n₀ + 1 + (j + 1) - 2 - j + 1 = n₀ + 1 := by omega
        rw [e2] at hK
        rw [hqk] at hv
        exact hK v hv w
      · have hG' : GLEq k π.ρ n₀ (by omega) (j : ℝ) (chain hUD hψc hψ1 π.ρ hsm B j) := gLEq_congr (by omega) hG
        exact hG' g v w
  obtain ⟨hE2, hE4⟩ := hE24
  refine top_core (by omega : n ≤ n + (j + 1)) π.ρ (derivB ψ (j + 1) π).ρ
    (hUAd ψ hψc hψ1 n (j + 1) π hsm hirr) q hqs hqe (j : ℝ) ((1 - ((j + 1 : ℕ) : ℝ)) / 2) (by push_cast; ring)
    (chain hUD hψc hψ1 π.ρ hsm B j) hE1 hE2 hE3 hE4 ?_
  intro C hC1 hC2 hC3 hC4
  refine lift hUD hψc hψ1 π.ρ hsm B hUL hTB hirr hB j (by omega) C hC1 (fun v hv w => hC2 v (hker hv) w) ?_ hC4
  refine mirEq_congr (a := n) (ha := by omega) (by omega) rfl ?_
  intro p hp v w
  obtain ⟨hact, hdet⟩ := mir_act ψ (by omega : n + 1 ≤ n + (j + 1)) π.ρ (derivB ψ (j + 1) π).ρ q hqe hq2 ⟨p, hp⟩
  have e : C (π.ρ (blkAt k (n + 1) (n + (j + 1)) (by omega) p) v) (π.ρ (blkAt k (n + 1) (n + (j + 1)) (by omega) p) w) =
      C (π.ρ (blkAt k n (n + (j + 1)) (by omega) (mirabolicProjection k n ⟨p, hp⟩)) v)
        (π.ρ (blkAt k n (n + (j + 1)) (by omega) (mirabolicProjection k n ⟨p, hp⟩)) w) :=
    factor hC1.1 q hC2 ((hact v).trans (hqe _ v).symm) ((hact w).trans (hqe _ w).symm)
  rw [e, hC3, ← hdet]
end PositivityTheory.RgUd.Form.U.Asm
