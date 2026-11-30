-- Prove2me | solution 1 for PI.OmLocU.isOpen_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:29.027806+00:00
-- url     : https://prove2.me/submissions/1fe76074-8fec-46a7-9e75-c8b1bb7cdbeb

import Mathlib
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Definitions.hex_c1.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementA
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Theorems.hex_60.hex_d4.Thm_PI_OmLocU_isOpen_oEv
import Theorems.hex_11.hex_bb.Thm_PI_OmLocU_exists_int_smul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_3a.Thm_PI_VolStabSW_HasDens_add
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
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {n : ℕ} (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution
    (hL : ∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ) :
    IsOpen (latLoc (E := E) v Λ : Set (Fin n → Fv F v ⊗[F] E)) := by
  classical
  obtain ⟨L, hLat, rfl⟩ := hL
  have hsp := hLat.span_eq_top
  have hm : ∀ i : Fin n, ∃ m : ℤ, m ≠ 0 ∧ m • (Pi.single i (1 : E) : Fin n → E) ∈ L := fun i =>
    exists_int_smul_mem L _ (by rw [hsp]; exact Submodule.mem_top)
  choose m hm0 hmL using hm
  set N : ℤ := ∏ i, m i with hNdef
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hm0 i
  have hNL : ∀ i, N • (Pi.single i (1 : E) : Fin n → E) ∈ L := by
    intro i
    have e : N = (∏ j ∈ Finset.univ.erase i, m j) * m i :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    rw [e, mul_smul]
    exact zsmul_mem (hmL i) _
  set c : Fv F v := algebraMap F (Fv F v) (N : F) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef, ne_eq, map_eq_zero_iff _ (algebraMap F (Fv F v)).injective]
    exact_mod_cast hN0
  have hkey : ∀ i, ∀ o ∈ OEv (E := E) v, c • (Pi.single i o : Fin n → Fv F v ⊗[F] E) ∈
      latLoc (E := E) v (L : Set (Fin n → E)) := by
    intro i o ho
    unfold OEv at ho
    rw [SetLike.mem_coe] at ho
    induction ho using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, -, rfl⟩ := hy
      have hxL : (x : E) • (N • (Pi.single i (1 : E) : Fin n → E)) ∈ L := by
        have h := L.smul_mem x (hNL i)
        rwa [← algebraMap_smul E x] at h
      have e : c • (Pi.single i (inclR (F := F) (Fv F v) (x : E)) : Fin n → Fv F v ⊗[F] E) =
          ratV (F := F) (Fv F v) ((x : E) • (N • (Pi.single i (1 : E) : Fin n → E))) := by
        funext j
        by_cases hij : j = i
        · subst hij
          simp only [Pi.smul_apply, Pi.single_eq_same, ratV]
          show c • ((1 : Fv F v) ⊗ₜ[F] (x : E)) = (1 : Fv F v) ⊗ₜ[F] ((x : E) • (N • (1 : E)))
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hcdef, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]
          congr 1
          rw [Algebra.smul_def, map_intCast, zsmul_eq_mul, mul_one, smul_eq_mul, mul_comm]
        · simp [ratV, hij, inclR]
      rw [e]
      exact Submodule.subset_span ⟨_, hxL, rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
      rw [Pi.single_add, smul_add]
      exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have e : c • (Pi.single i (r • y) : Fin n → Fv F v ⊗[F] E) =
          r • (c • (Pi.single i y : Fin n → Fv F v ⊗[F] E)) := by
        rw [Pi.single_smul', smul_comm]
      rw [e]
      exact Submodule.smul_mem _ r hy
  set W : Set (Fin n → Fv F v ⊗[F] E) := ⋂ i, (fun y : Fin n → Fv F v ⊗[F] E => c⁻¹ • y i) ⁻¹'
    OEv (E := E) v with hWdef
  have hWo : IsOpen W := isOpen_iInter_of_finite fun i =>
    (isOpen_oEv v).preimage ((continuous_apply i).const_smul c⁻¹)
  have hW0 : (0 : Fin n → Fv F v ⊗[F] E) ∈ W := by
    simp only [hWdef, Set.mem_iInter, Set.mem_preimage, Pi.zero_apply, smul_zero]
    exact fun _ => oEv_zero v
  have hWsub : W ⊆ latLoc (E := E) v (L : Set (Fin n → E)) := by
    intro y hy
    simp only [hWdef, Set.mem_iInter, Set.mem_preimage] at hy
    have e : y = ∑ i, c • (Pi.single i (c⁻¹ • y i) : Fin n → Fv F v ⊗[F] E) := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul', smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => hkey i _ (hy i)
  exact AddSubgroup.isOpen_of_mem_nhds (latLoc (E := E) v (L : Set (Fin n → E))).toAddSubgroup
    (Filter.mem_of_superset (hWo.mem_nhds hW0) hWsub)
end PI.OmLocU
