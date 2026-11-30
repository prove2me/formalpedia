-- Prove2me | solution 1 for GlobalTheory.DepletedValue.good_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:44:39.656405+00:00
-- url     : https://prove2.me/submissions/2258fa3a-7ca7-4fc1-a712-e31c41a81580

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorRaisesLevelStatement
import Definitions.hex_6b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqEqOfPosCoeffEqStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPeriodicWeightsIsModularFormStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedHeckeUHeckeVStatement
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentitiesStatement
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformPropertiesStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_17.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqMulAndQExpansionStatement
import Definitions.hex_f8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsEqMulDepEisStatement
import Definitions.hex_aa.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedEisensteinProductValueNeZeroOfRankin
import Theorems.hex_50.hex_21.Thm_GlobalTheory_DepletedValue_mul_smul_right
import Theorems.hex_2d.hex_5e.Thm_GlobalTheory_DepletedValue_lam_smul
import Theorems.hex_65.hex_9e.Thm_GlobalTheory_DepletedValue_mul_zero_right
import Theorems.hex_ee.hex_77.Thm_GlobalTheory_DepletedValue_lam_zero
import Theorems.hex_3e.hex_74.Thm_GlobalTheory_DepletedValue_char_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_90.hex_ba.Thm_GlobalTheory_T_dirichletCharFiniteFourierTransform_properties
import Theorems.hex_17.hex_a4.Thm_GlobalTheory_T_modularFormCoeffSeq_eq_of_pos_coeff_eq
import Theorems.hex_3c.hex_99.Thm_GlobalTheory_T_modularFormCoeffSeq_linear_structure
import Theorems.hex_42.hex_21.Thm_GlobalTheory_T_modularFormCoeffSeq_mul_and_qExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.DepletedValue
namespace GlobalTheory.DepletedValue
theorem _root_.solution (e N l : ℕ) (χ θ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ l) (φ : DirichletCharacter ℂ (N * l))
    (c₀ c₁ : ℂ) (B : ℕ) (c : ℕ → ℂ) (he : 1 ≤ e) (hN : 0 < N) (hl : l.Prime) (hlN : ¬ l ∣ N) (hψ : ψ ≠ 1)
    (hφ : ∀ d : ℤ, ch φ d = ch (θ * χ) d * ch ψ d)
    (hF : MF e (N * l) (fun d => ch ψ d * ch θ d) (eis e c₀ (ch ψ) (ch θ)))
    (hE : MF (e + 1) (N * l) (ch φ⁻¹) (eis (e + 1) c₁ (hat φ) fun _ => 1))
    (hlam : lam B c (mul (eis e c₀ (ch ψ) (ch θ)) (eis (e + 1) c₁ (hat φ) fun _ => 1)) ≠ 0) :
    ∃ c' : ℂ, MF (2 * e + 1) (N * l) (ch χ⁻¹) (mul (eis e c₀ (ch ψ) (ch θ)) (eis (e + 1) c' (fun y => ch ψ⁻¹ y * hat ⇑(θ * χ) y) fun _ => 1)) ∧
      lam B c (mul (eis e c₀ (ch ψ) (ch θ)) (eis (e + 1) c' (fun y => ch ψ⁻¹ y * hat ⇑(θ * χ) y) fun _ => 1)) ≠ 0 := by
  have hcop : N.Coprime l := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hl).2 hlN))
  set κ : ℂ := ch (θ * χ) l * ch ψ N * hat ψ 1 with hκ
  have hhat : ∀ x, hat φ x = κ * (ch ψ⁻¹ x * hat ⇑(θ * χ) x) := by
    intro x
    rw [(GlobalTheory.T.dirichletCharFiniteFourierTransform_properties).2.1 N l (θ * χ) ψ φ hN hl.pos hcop hφ x, ((GlobalTheory.T.dirichletCharFiniteFourierTransform_properties).2.2 l ψ hl).1 hψ |>.2 x, hκ]
    ring
  have hEn : ∀ c' : ℂ, ∀ n, n ≠ 0 → (eis (e + 1) c₁ (hat φ) fun _ => 1) n = κ * (eis (e + 1) c' (fun y => ch ψ⁻¹ y * hat ⇑(θ * χ) y) fun _ => 1) n := by
    intro c' n hn
    simp only [eis, if_neg hn, Finset.mul_sum, hhat]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hκ0 : κ ≠ 0 := by
    intro h0
    have hz : (eis (e + 1) c₁ (hat φ) fun _ => 1) = 0 :=
      GlobalTheory.T.modularFormCoeffSeq_eq_of_pos_coeff_eq (e + 1) (N * l) _ _ _ (by omega) (Nat.mul_pos hN hl.pos) hE (GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) (N * l) _).1
        (fun n hn => by rw [hEn 0 n hn, h0, zero_mul]; rfl)
    rw [hz, mul_zero_right, lam_zero] at hlam
    exact hlam rfl
  refine ⟨c₁ / κ, ?_, ?_⟩ <;>
  have hEE : (eis (e + 1) (c₁ / κ) (fun y => ch ψ⁻¹ y * hat ⇑(θ * χ) y) fun _ => 1) = κ⁻¹ • (eis (e + 1) c₁ (hat φ) fun _ => 1) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [eis, div_eq_inv_mul]
    · rw [Pi.smul_apply, hEn (c₁ / κ) n hn, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
  · rw [hEE]
    have h1 := ((GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) (N * l) _).2.2.1 κ⁻¹ _ hE).1
    have h2 := GlobalTheory.T.modularFormCoeffSeq_mul_and_qExpansion.2 _ _ _ _ _ _ _ hF h1
    have hw : e + (e + 1) = 2 * e + 1 := by ring
    rw [hw] at h2
    exact (GlobalTheory.T.modularFormCoeffSeq_linear_structure (2 * e + 1) (N * l) _).2.2.2.1 _ _ (fun d hd => char_eq χ θ ψ φ hφ d hd) h2
  · rw [hEE, mul_smul_right, lam_smul]
    exact mul_ne_zero (inv_ne_zero hκ0) hlam
end GlobalTheory.DepletedValue
