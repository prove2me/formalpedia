-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.restPh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:26:47.768694+00:00
-- url     : https://prove2.me/submissions/9a0845c8-7665-464e-8dca-a136325d37f5

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
import Theorems.hex_53.hex_e3.Thm_Formalism_MainNotions_G_symbolGeneratorData_Spl_pow
import Theorems.hex_65.hex_8f.Thm_Formalism_MainNotions_G_symbolGeneratorData_Spl_mul
import Theorems.hex_98.hex_c1.Thm_Formalism_MainNotions_G_symbolGeneratorData_Spl_prod
import Theorems.hex_99.hex_7e.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_hr
import Theorems.hex_fe.hex_56.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_DsO_mem
import Theorems.hex_d5.hex_13.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_DsO_map
import Theorems.hex_2f.hex_38.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_DlO_mem
import Theorems.hex_b3.hex_f6.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_DlO_map
import Theorems.hex_b8.hex_40.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_DlO_period
import Theorems.hex_a8.hex_0d.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_Dseg
import Theorems.hex_81.hex_72.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_Wseg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_cc.hex_a9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_of_supp
import Theorems.hex_00.hex_1c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_map
import Theorems.hex_1e.hex_fe.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_prod_shift
import Theorems.hex_9d.hex_74.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_prod_tops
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution : RestPh := by
  intro p n' r K _ _ _ _ O _ _ _ _ X c'
  have hr := ph_hr X
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hπ : (p : MvPolynomial (TV n' (r + K)) O) ∈ X.SS := natCast_mem _ _
  have hπc : (p : MvPolynomial (TV n' (r + K)) O) ^ c' ∈ X.SS := pow_mem hπ _
  have hD : ∀ (j x : ℤ), x ∈ nonW X.Fr j → Spl X.SS ((p : MvPolynomial (TV n' (r + K)) O) ^ c')
      (X.DsO ((posOf n' x).val : ℤ) ^ (X.m1 c' - c')) ((phSeg O K p X.Fr j (Dseg X.Fr O K x)) ^ (X.m1 c')) := by
    intro j x hx
    obtain ⟨h, hh, he⟩ := ph_Dseg X j x hx
    rw [he]
    exact Spl_pow X.SS _ _ h hπ (ph_DsO_mem X _) hh _ _ c' (Nat.one_le_pow _ _ hp)
  have hW : ∀ j : ℤ, Spl X.SS ((p : MvPolynomial (TV n' (r + K)) O) ^ c')
      (X.DlO (j - 1) ^ (X.m2 c' - c')) ((phSeg O K p X.Fr j (Wseg X.Fr j O K)) ^ (X.m2 c')) := by
    intro j
    obtain ⟨h, hh, he⟩ := ph_Wseg X j
    rw [he]
    exact Spl_pow X.SS _ _ h hπ (ph_DlO_mem X _) hh _ _ c' (Nat.one_le_pow _ _ hp)
  have hj : ∀ j ∈ Finset.range X.Fr.J, Spl X.SS ((p : MvPolynomial (TV n' (r + K)) O) ^ c')
      ((∏ x ∈ nonW X.Fr (j : ℤ), X.DsO ((posOf n' x).val : ℤ) ^ (X.m1 c' - c')) *
        X.DlO ((j : ℤ) - 1) ^ (X.m2 c' - c'))
      (phSeg O K p X.Fr (j : ℤ) (Dv X.Fr (j : ℤ) O K (X.m1 c') (X.m2 c'))) := by
    intro j _
    unfold Dv
    rw [map_mul, map_prod, map_pow]
    simp only [map_pow]
    exact Spl_mul X.SS hπc (prod_mem fun x _ => pow_mem (ph_DsO_mem X _) _) (pow_mem (ph_DlO_mem X _) _)
      (Spl_prod X.SS hπc _ _ _ (fun x _ => pow_mem (ph_DsO_mem X _) _) (fun x hx => hD j x hx)) (hW j)
  obtain ⟨H0, hH0, Y0, hY0, he⟩ := Spl_prod X.SS hπc (Finset.range X.Fr.J) _ _
    (fun j _ => mul_mem (prod_mem fun x _ => pow_mem (ph_DsO_mem X _) _) (pow_mem (ph_DlO_mem X _) _)) hj
  rw [Finset.prod_mul_distrib,
    ph_prod_tops X.Fr X.hV hr (fun s => X.DsO (s.val : ℤ) ^ (X.m1 c' - c')),
    ph_prod_shift X.Fr.J X.hV.1 (fun j => X.DlO j ^ (X.m2 c' - c')) (fun j => by
      show X.DlO (j + X.Fr.J) ^ _ = _
      rw [ph_DlO_period])] at he
  refine ⟨MvPolynomial.map (algebraMap O (KK O))
      ((∏ j ∈ Finset.range X.Fr.J, X.DlO (j : ℤ) ^ (c' * (alphaMax p X.Fr (r + K) - alpha p X.Fr (r + K) (j : ℤ)))) * H0),
    MvPolynomial.map (algebraMap O (KK O)) Y0,
    bc_IT_of_supp X.Fr _ (mul_mem (prod_mem fun j _ => pow_mem (ph_DlO_mem X _) _) hH0), inWj_map _, ?_⟩
  rw [he]
  simp only [map_add, map_mul, map_prod, map_pow, ph_DsO_map, ph_DlO_map]
  have E1 : ∏ s ∈ X.Fr.TT, X.sb (Dtop p n' O X.Fr X.hH.2.2.1 X.g (s.val : ℤ)) ^ (X.m1 c' - c') =
      X.sb (DtopProd p n' O X.Fr X.hH.2.2.1 X.g ((2 * X.Q + 3) * c')) * X.DkQ := by
    unfold Ctx.DkQ DtopProd
    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_pow, map_pow, ← pow_add]
    congr 1
    unfold Ctx.m1
    omega
  have E2 : ∏ j ∈ Finset.range X.Fr.J, X.sb (Del p n' O X.Fr X.g (j : ℤ)) ^ (X.m2 c' - c') =
      (X.sb (R0 p n' O X.Fr X.g)) ^ c' * (∏ j ∈ Finset.range X.Fr.J, (X.sb (Del p n' O X.Fr X.g j)) ^ c') *
        ∏ j ∈ Finset.range X.Fr.J, X.sb (Del p n' O X.Fr X.g (j : ℤ)) ^
          (c' * (alphaMax p X.Fr (r + K) - alpha p X.Fr (r + K) (j : ℤ))) := by
    unfold R0
    rw [map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [map_pow, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    have hle : alpha p X.Fr (r + K) (j : ℤ) ≤ alphaMax p X.Fr (r + K) :=
      Finset.le_sup (f := fun j : ℕ => alpha p X.Fr (r + K) (j : ℤ)) hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    unfold Ctx.m2
    rw [hd, Nat.add_sub_cancel_left, Nat.mul_add, Nat.mul_comm c' (alpha p X.Fr (r + K) (j : ℤ))]
    omega
  have E3 : (MvPolynomial.map (algebraMap O (KK O))) (p : MvPolynomial (TV n' (r + K)) O) ^ c' =
      C (algebraMap O (KK O) (p : O)) ^ c' := by
    simp
  rw [E1, E2, E3]
  unfold Ctx.fixedSymbolFactor
  ring
end Formalism.MainNotions.G.symbolGeneratorData
