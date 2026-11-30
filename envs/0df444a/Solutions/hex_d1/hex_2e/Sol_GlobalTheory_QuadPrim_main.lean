-- Prove2me | solution 1 for GlobalTheory.QuadPrim.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:26:13.629159+00:00
-- url     : https://prove2.me/submissions/1cdc0895-c824-4755-8151-485c1c52351c

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Theorems.hex_b8.hex_f9.Thm_GlobalTheory_QuadPrim_eq_of_eqOn_coprime
import Theorems.hex_32.hex_62.Thm_GlobalTheory_QuadPrim_IsPrimQuad_mul
import Theorems.hex_a6.hex_e8.Thm_GlobalTheory_QuadPrim_IsPrimQuad_pow
import Theorems.hex_f6.hex_f5.Thm_GlobalTheory_QuadPrim_isPrimQuad_jacobi
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_QuadPrim_isPrimQuad_chi8
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9c.hex_29.Thm_GlobalTheory_kronSym_neg_eq_jacobiSym_and_two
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.QuadPrim
namespace GlobalTheory.QuadPrim
theorem _root_.solution : ∀ q d : ℕ, q.Prime → d.Prime → q % 4 = 3 → d % 4 = 3 → q ≠ d → ∀ (i j k : Fin 2), (i.1 + j.1 ≠ 0) → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), GlobalTheoryTheory.Induces χ (fun a => GlobalTheoryTheory.chi8 a ^ k.1 * GlobalTheoryTheory.chDir d a ^ j.1 * GlobalTheoryTheory.psDir q a ^ i.1) (8 * q * d) → N = 8 ^ k.1 * d ^ j.1 * q ^ i.1 ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧ GlobalTheoryTheory.IsRealChar χ ∧ ∀ a : ℕ, 0 < a → (k.1 = 0 → χ (a : ZMod N) = GlobalTheoryTheory.chDir d a ^ j.1 * GlobalTheoryTheory.psDir q a ^ i.1) := by
  intro q d hq hd hq4 hd4 hqd i j k hij N _ χ hχ
  obtain ⟨hK, hK2⟩ := GlobalTheory.kronSym_neg_eq_jacobiSym_and_two
  have hq2 : q ≠ 2 := by omega
  have hd2 : d ≠ 2 := by omega
  have c8 : ∀ p : ℕ, p.Prime → p ≠ 2 → Nat.Coprime 8 p := fun p hp h2 =>
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hp).mpr h2.symm)
  have cdq : Nat.Coprime d q := (Nat.coprime_primes hd hq).mpr hqd.symm
  have n8 : (8 : ℕ) ^ k.1 ≠ 0 := pow_ne_zero _ (by norm_num)
  have nd : d ^ j.1 ≠ 0 := pow_ne_zero _ hd.ne_zero
  have nq : q ^ i.1 ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hP := ((isPrimQuad_chi8.pow k).mul n8 nd (Nat.Coprime.pow _ _ (c8 d hd hd2))
    ((isPrimQuad_jacobi hd hd2).pow j)).mul (mul_ne_zero n8 nd) nq
    (Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (c8 q hq hq2)) (Nat.Coprime.pow _ _ cdq))
    ((isPrimQuad_jacobi hq hq2).pow i)
  obtain ⟨⟨ψ, hψ, hψf⟩, htri⟩ := hP
  have : NeZero (8 ^ k.1 * d ^ j.1 * q ^ i.1) := ⟨mul_ne_zero (mul_ne_zero n8 nd) nq⟩
  have hch : ∀ a : ℕ, 0 < a → GlobalTheoryTheory.chDir d a = ((jacobiSym (a : ℤ) d : ℤ) : ℂ) := by
    intro a ha
    rw [GlobalTheoryTheory.chDir, GlobalTheoryTheory.kron, hK d a hd4 ha]
  have hps : ∀ a : ℕ, 0 < a → GlobalTheoryTheory.psDir q a = ((jacobiSym (a : ℤ) q : ℤ) : ℂ) := by
    intro a ha
    rw [GlobalTheoryTheory.psDir, GlobalTheoryTheory.kron, hK q a hq4 ha]
  obtain ⟨hN, hval⟩ := eq_of_eqOn_coprime (M := 8 * q * d)
    (mul_ne_zero (mul_ne_zero (by norm_num) hq.ne_zero) hd.ne_zero) χ ψ hχ.1 hψ (by
      intro a ha
      have hodd : Odd a := by
        have : a.Coprime 2 := ha.coprime_dvd_right
          (((show 2 ∣ 8 by norm_num).mul_right q).mul_right d)
        exact Nat.coprime_two_right.mp this
      rw [hχ.2 a ha, hψf]
      beta_reduce
      rw [hch a hodd.pos, hps a hodd.pos, GlobalTheoryTheory.chi8, GlobalTheoryTheory.kron, hK2 a hodd])
  have hquad : χ.IsQuadratic := by
    intro x
    rw [← ZMod.natCast_zmod_val x, hval, hψf]
    exact htri _
  refine ⟨hN, hquad.sq_eq_one, ?_, ?_, ?_⟩
  · intro h1
    have hc : N = 1 := hχ.1.symm.trans (DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1)
    rw [hc] at hN
    have h2 := Nat.eq_one_of_mul_eq_one_left hN.symm
    have h3 := Nat.eq_one_of_mul_eq_one_left (Nat.eq_one_of_mul_eq_one_right hN.symm)
    rw [Nat.pow_eq_one] at h2 h3
    omega
  · intro x
    rcases hquad x with h | h | h <;> simp [h]
  · intro a ha hk
    rw [hval, hψf, hch a ha, hps a ha]
    simp [hk]
end GlobalTheory.QuadPrim
