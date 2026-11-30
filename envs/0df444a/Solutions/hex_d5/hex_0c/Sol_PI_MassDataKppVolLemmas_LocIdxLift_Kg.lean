-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocIdxLift_Kg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:56:23.046667+00:00
-- url     : https://prove2.me/submissions/63f18510-033c-484c-a3ec-815b466b19f2

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Theorems.hex_cf.hex_d1.Thm_PI_MassDataKppVolLemmas_LocIdxLift_piV_same
import Theorems.hex_17.hex_ee.Thm_PI_MassDataKppVolLemmas_LocIdxLift_piV_ne
import Theorems.hex_06.hex_fc.Thm_PI_MassDataKppVolLemmas_LocIdxLift_vecV_mulVec
import Theorems.hex_84.hex_4f.Thm_PI_MassDataKppVolLemmas_LocIdxLift_psiV_fmat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_da.hex_3a.Thm_PI_FinKW_LocTo_mem_local_lattice_iff
import Theorems.hex_63.hex_e8.Thm_PI_FinKW_local_vector_injective
import Theorems.hex_6f.hex_e0.Thm_PI_FinKW_memLocFrom_of
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff
import Theorems.hex_3c.hex_36.Thm_PI_MassDataKppVolLemmas_Bridge_tf_surjective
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
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
variable (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (p : HeightOneSpectrum (𝓞 I.F)) (g : ℕ) (hg : g ≠ 0) (y : HA (Fv I.F p) I.cm.sig I.J)
    (hy : y ∈ Formalism.L2.SG.TypedSets.Kgv I.cm.sig I.J (I.L : Set (Fin I.n → I.E)) g p) :
    ∃ x ∈ I.Kg g, piV I p (tf I hb x) = y := by
  obtain ⟨x, hx⟩ := Bridge_tf_surjective I hb (liftHA I p y)
  have hcomp : ∀ v, v ≠ p → piV I v (tf I hb x) = 1 := fun v h => by rw [hx, LocIdxLift_piV_ne I p v h]
  have hsame : piV I p (tf I hb x) = y := by rw [hx, LocIdxLift_piV_same]
  refine ⟨x, ⟨?_, ?_⟩, hsame⟩
  · rw [← Bridge_mem_Kf_iff I hb, Kf, Subgroup.mem_iInf]
    intro v
    show HA.mat (Fv I.F v) I.cm.sig I.J (piV I v (tf I hb x)) ∈ Kloc v (I.L : Set (Fin I.n → I.E))
    by_cases h : v = p
    · subst h; rw [hsame]; exact hy.1
    · rw [hcomp v h]; exact (Kloc v _).one_mem
  · intro w hw
    let w' := (I.fmat x - 1) *ᵥ w
    let c : I.E ⊗[I.F] Af I.F := algebraMap I.F _ ((g : I.F)⁻¹)
    have hgF : (g : I.F) ≠ 0 := by exact_mod_cast hg
    refine ⟨c • w', ?_, ?_⟩
    · apply PI.FinKW.memLocFrom_of PI.FinKW.local_vector_injective I
      intro v
      have e1 : PI.FinKW.vecV I v (c • w') = PI.FinKW.psiV I v c • PI.FinKW.vecV I v w' := by
        funext i; simp [PI.FinKW.vecV, map_mul]
      have e2 : PI.FinKW.vecV I v w' = ((HA.mat (Fv I.F v) I.cm.sig I.J (piV I v (tf I hb x)) :
          GL (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) - 1 : Matrix (Fin I.n) (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) *ᵥ
            PI.FinKW.vecV I v w := by
        rw [LocIdxLift_vecV_mulVec, Matrix.map_sub _ (map_sub _), LocIdxLift_psiV_fmat I hb,
          Matrix.map_one _ (map_zero _) (map_one _)]
      rw [e1, e2]
      by_cases h : v = p
      · subst h
        have hwv := PI.FinKW.LocTo.mem_local_lattice_iff I w hw v
        obtain ⟨z, hz, he⟩ := hy.2 _ hwv
        rw [hsame, he]
        convert hz using 1
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, c, AlgHom.commutes, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Pi.mul_apply,
          Pi.natCast_apply]
        rw [← mul_assoc, ← map_natCast (algebraMap I.F (Fv I.F v ⊗[I.F] I.E)) g, ← map_mul,
          inv_mul_cancel₀ hgF, map_one, one_mul]
      · rw [hcomp v h]
        have : ((HA.mat (Fv I.F v) I.cm.sig I.J (1 : HA (Fv I.F v) I.cm.sig I.J) :
            GL (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) : Matrix (Fin I.n) (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) = 1 := rfl
        rw [this, sub_self, Matrix.zero_mulVec, smul_zero]
        exact zero_mem _
    · rw [smul_smul]
      have : (g : I.E ⊗[I.F] Af I.F) * c = 1 := by
        simp only [c]
        rw [← map_natCast (algebraMap I.F (I.E ⊗[I.F] Af I.F)) g, ← map_mul, mul_inv_cancel₀ hgF, map_one]
      rw [this, one_smul]
end PI.MassDataKppVolLemmas
