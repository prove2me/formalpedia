-- Prove2me | solution 1 for Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.congruence_annihilates_rho_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:10:27.822261+00:00
-- url     : https://prove2.me/submissions/4294aac3-4638-4dde-b9ef-9b0c5bec30ce

import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
import Theorems.hex_a5.hex_95.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_inSpan_scal
import Theorems.hex_51.hex_65.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_psi_sum
import Theorems.hex_67.hex_02.Thm_P2M_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_eel_inR__fffd1ccc443d
import Theorems.hex_c1.hex_2e.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_psi_E
import Theorems.hex_bb.hex_c6.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_psi_scal
import Theorems.hex_e1.hex_3a.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_matQ_mul
import Theorems.hex_04.hex_c7.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_matQ_zero
import Theorems.hex_e1.hex_d2.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_matQ_sum
import Theorems.hex_e4.hex_63.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_matQ_scal
import Theorems.hex_f2.hex_10.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_congruence_discriminant_mem
import Theorems.hex_7a.hex_05.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_yg_inY
import Theorems.hex_03.hex_ec.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_zz_facts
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TypePrimeCongruences Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
  (π : N.X i) (S : IdempotentChoiceData N i)
namespace Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
theorem _root_.solution (hG : GoodCongruenceObjects N r ρ π S) (φ : (S.X' → MatN N i) →ₗ[N.O i] KOr N i) (w : KOr N i)
    (h1 : ∀ a, InR' N r S a → ∀ y, InY N r S y → φ (a * y) = matQ N (S.ψρ a) (φ y))
    (h2 : ∀ γ : GE N, φ (yg N r S γ) =
      matQ N ((((chiU N i 1 γ)⁻¹ : (N.O i)ˣ) : N.O i) • rhoO N i ρ π γ - 1) w) :
    del51 N S S.π' ^ 2 • w = 0 := by
  have hEin := eel_inR' N r ρ π S hG
  obtain ⟨m, t, γ, ht, hE⟩ := hEin
  obtain ⟨hY, hEz⟩ := zz_facts N r ρ π S hG m t γ ht hE
  obtain ⟨hψρ, hψχ⟩ := psi_E N r ρ π S hG
  obtain ⟨hsρ, hsχ⟩ := psi_sum N r ρ π S hG m t γ ht
  rw [← hE] at hsρ hsχ
  have h0 : 0 < R.t := by have := R.rank_add_five_le; omega
  have hsumρ : ∑ k, t k S.π' • rhoO N i ρ π (γ k) = 0 := by rw [← hsρ, hψρ]
  have hsumχ : ∑ k, t k S.π' * ((chiU N i 1 (γ k) : (N.O i)ˣ) : N.O i) = del51 N S S.π' := by
    have := hsχ ⟨0, h0⟩
    rw [hψχ ⟨0, h0⟩] at this
    simpa using this.symm
  have hφz : φ (zz N r S m t γ) = (-(del51 N S S.π')) • w := by
    unfold zz
    rw [map_sum]
    have hk : ∀ k, φ ((fun x' => (t k x' * ((chiU N i 1 (γ k) : (N.O i)ˣ) : N.O i)) • (1 : MatN N i)) *
        yg N r S (γ k)) = matQ N (((t k S.π' * ((chiU N i 1 (γ k) : (N.O i)ˣ) : N.O i)) •
          (1 : Matrix (Fin R.r) (Fin R.r) (N.O i))) *
          ((((chiU N i 1 (γ k))⁻¹ : (N.O i)ˣ) : N.O i) • rhoO N i ρ π (γ k) - 1)) w := by
      intro k
      have hmem : (fun x' => t k x' * ((chiU N i 1 (γ k) : (N.O i)ˣ) : N.O i)) ∈ S.T' :=
        S.T'.mul_mem (ht k) (S.T'.algebraMap_mem ((chiU N i 1 (γ k) : (N.O i)ˣ) : N.O i))
      rw [h1 _ (inSpan_scal N S.T' _ _ hmem) _ (yg_inY N r S (γ k)),
        (psi_scal N r ρ π S hG _ hmem).1, h2, matQ_mul]
    simp only [hk]
    rw [← matQ_sum]
    have hm : ∑ k, ((t k S.π' * ((chiU N i 1 (γ k) : (N.O i)ˣ) : N.O i)) •
          (1 : Matrix (Fin R.r) (Fin R.r) (N.O i))) *
          ((((chiU N i 1 (γ k))⁻¹ : (N.O i)ˣ) : N.O i) • rhoO N i ρ π (γ k) - 1) =
        (-(del51 N S S.π')) • (1 : Matrix (Fin R.r) (Fin R.r) (N.O i)) := by
      have e1 : ∀ k, ((t k S.π' * ((chiU N i 1 (γ k) : (N.O i)ˣ) : N.O i)) •
          (1 : Matrix (Fin R.r) (Fin R.r) (N.O i))) *
          ((((chiU N i 1 (γ k))⁻¹ : (N.O i)ˣ) : N.O i) • rhoO N i ρ π (γ k) - 1) =
          t k S.π' • rhoO N i ρ π (γ k) -
            (t k S.π' * ((chiU N i 1 (γ k) : (N.O i)ˣ) : N.O i)) • (1 : Matrix (Fin R.r) (Fin R.r) (N.O i)) := by
        intro k
        rw [smul_one_mul, smul_sub, smul_smul, Units.mul_inv_cancel_right]
      simp only [e1]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsumρ, hsumχ, zero_sub, neg_smul]
    rw [hm, matQ_scal]
  have hA : φ (Eel N S * zz N r S m t γ) = 0 := by
    rw [h1 _ (eel_inR' N r ρ π S hG) _ hY, hψρ, matQ_zero]
  have hB : φ ((fun x' => del51 N S x' • (1 : MatN N i)) * zz N r S m t γ) =
      del51 N S S.π' • φ (zz N r S m t γ) := by
    rw [h1 _ (inSpan_scal N S.T' _ _ (congruence_discriminant_mem N r ρ π S hG)) _ hY,
      (psi_scal N r ρ π S hG _ (congruence_discriminant_mem N r ρ π S hG)).1, matQ_scal]
  rw [hEz, hB, hφz, smul_smul] at hA
  rw [pow_two]
  have : (del51 N S S.π' * del51 N S S.π') • w = -((del51 N S S.π' * -del51 N S S.π') • w) := by
    rw [← neg_smul]; congr 1; ring
  rw [this, hA, neg_zero]
end Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
