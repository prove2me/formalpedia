-- Prove2me | solution 1 for GlobalTheory.DepletedValue.good_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:19:20.036759+00:00
-- url     : https://prove2.me/submissions/6066cf6f-ce5e-4dcc-9041-2ea2e7c49184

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
import Theorems.hex_94.hex_0b.Thm_GlobalTheory_DepletedValue_ch_ne_zero
import Theorems.hex_83.hex_a3.Thm_GlobalTheory_DepletedValue_ch_inv
import Theorems.hex_c9.hex_bc.Thm_GlobalTheory_DepletedValue_ch_mul
import Theorems.hex_b9.hex_6e.Thm_GlobalTheory_DepletedValue_ch_one
import Theorems.hex_0a.hex_c2.Thm_GlobalTheory_DepletedValue_ch_dvd
import Theorems.hex_32.hex_47.Thm_GlobalTheory_DepletedValue_coprime_left
import Theorems.hex_a8.hex_1f.Thm_GlobalTheory_DepletedValue_coprime_right
import Theorems.hex_50.hex_21.Thm_GlobalTheory_DepletedValue_mul_smul_right
import Theorems.hex_97.hex_f8.Thm_GlobalTheory_DepletedValue_mul_smul_left
import Theorems.hex_8a.hex_64.Thm_GlobalTheory_DepletedValue_mul_add_right
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_DepletedValue_lam_add
import Theorems.hex_2d.hex_5e.Thm_GlobalTheory_DepletedValue_lam_smul
import Theorems.hex_39.hex_65.Thm_GlobalTheory_DepletedValue_U_FF
import Theorems.hex_17.hex_73.Thm_GlobalTheory_DepletedValue_ch_one_of_not_dvd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_cb.hex_f1.Thm_GlobalTheory_T_coeffEisensteinSeriesTwisted_heckeU_heckeV
import Theorems.hex_ec.hex_96.Thm_GlobalTheory_T_coeffHeckeVOperator_raises_level
import Theorems.hex_58.hex_0b.Thm_GlobalTheory_T_coeffHecke_UV_cauchyProduct_identities
import Theorems.hex_90.hex_ba.Thm_GlobalTheory_T_dirichletCharFiniteFourierTransform_properties
import Theorems.hex_75.hex_a0.Thm_GlobalTheory_T_eisenstein_periodic_weights_isModularForm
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
theorem _root_.solution (e N l : ℕ) (χ θ : DirichletCharacter ℂ N) (φ : DirichletCharacter ℂ (N * l))
    (α c₀ c₁ : ℂ) (B : ℕ) (c : ℕ → ℂ) (he : 1 ≤ e) (hN : 0 < N) (hl : l.Prime) (hlN : ¬ l ∣ N) (hα0 : α ≠ 0)
    (hU : ∀ a, MF (2 * e + 1) (N * l) (ch χ⁻¹) a → lam B c (Uo l a) = α * lam B c a)
    (hθ : θ (-1) = (-1) ^ e * (1 : DirichletCharacter ℂ l) (-1)) (hχ : χ (-1) = -1) (hθχ : θ * χ ≠ 1)
    (hφ : ∀ d : ℤ, ch φ d = ch (θ * χ) d * ch (1 : DirichletCharacter ℂ l) d)
    (hF : MF e (N * l) (fun d => ch (1 : DirichletCharacter ℂ l) d * ch θ d) (eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ)))
    (hE : MF (e + 1) (N * l) (ch φ⁻¹) (eis (e + 1) c₁ (hat φ) fun _ => 1))
    (hlam : lam B c (mul (eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ)) (eis (e + 1) c₁ (hat φ) fun _ => 1)) ≠ 0)
    (hαχ : α ≠ (l : ℂ) ^ e * χ⁻¹ l) :
    ∃ c' : ℂ, MF (2 * e + 1) (N * l) (ch χ⁻¹) (mul (eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ))
        (eis (e + 1) c' (fun y => ch (1 : DirichletCharacter ℂ l)⁻¹ y * hat ⇑(θ * χ) y) fun _ => 1)) ∧
      lam B c (mul (eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ))
        (eis (e + 1) c' (fun y => ch (1 : DirichletCharacter ℂ l)⁻¹ y * hat ⇑(θ * χ) y) fun _ => 1)) ≠ 0 := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hcop : N.Coprime l := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hl).2 hlN))
  have hlZ : IsCoprime (l : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hNZ : IsCoprime (N : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  set θ' := θ * χ with hθ'
  set FF := eis e c₀ (ch (1 : DirichletCharacter ℂ l)) (ch θ) with hFF
  obtain ⟨hper, htw, hz⟩ := (GlobalTheory.T.dirichletCharFiniteFourierTransform_properties).1 N θ' hN

  obtain ⟨c'', hBs⟩ := GlobalTheory.T.eisenstein_periodic_weights_isModularForm (e + 1) N 1 (hat ⇑θ') (fun _ => 1) (ch θ'⁻¹) (fun _ => 1) (by omega) hN one_pos
    (hz hθχ) hper (fun _ => rfl) (fun d hd => ⟨fun x => htw d x (by simpa using hd), fun x => by simp⟩) (by
      have h1 : ch θ (-1) = θ (-1) := by simp [ch]
      have h2 : ch χ (-1) = χ (-1) := by simp [ch]
      have h3 : (1 : DirichletCharacter ℂ l) (-1) = 1 := MulChar.one_apply isUnit_one.neg
      rw [ch_inv, ch_mul, h1, h2, hθ, hχ, h3, pow_succ]
      simp
      rw [← inv_pow, inv_neg, inv_one])
  rw [Nat.mul_one] at hBs
  set Bs := eis (e + 1) c'' (hat ⇑θ') fun _ => 1 with hBsdef
  have hBsL : MF (e + 1) (N * l) (fun d => ch θ'⁻¹ d * 1) Bs := (GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) N _).2.2.2.2.1 _ _ (dvd_mul_right N l) hBs
  have hVBs : MF (e + 1) (N * l) (fun d => ch θ'⁻¹ d * 1) (Vo l Bs) := (GlobalTheory.T.coeffHeckeVOperator_raises_level (e + 1) N l _ Bs hl.pos).1 hBs
  set et := ch θ'⁻¹ (l : ℤ) with het
  have hVpart : ∀ n, n ≠ 0 → eis (e + 1) c'' (fun x => if (l : ℤ) ∣ x then hat ⇑θ' x else 0) (fun _ => 1) n = et * (l : ℂ) ^ e * Vo l Bs n := by
    intro n hn
    have := (GlobalTheory.T.coeffEisensteinSeriesTwisted_heckeU_heckeV (e + 1) l c'' et (hat ⇑θ') (fun _ => 1) hl).2 (by omega) (fun x => by rw [mul_comm]; exact htw l x hlZ) n hn
    simpa using this

  have hinv : (1 : DirichletCharacter ℂ l)⁻¹ = 1 := inv_one
  have hEE : (eis (e + 1) (c'' + (-(et * (l : ℂ) ^ e)) * c'') (fun y => ch (1 : DirichletCharacter ℂ l)⁻¹ y * hat ⇑θ' y) fun _ => 1) =
      Bs + (-(et * (l : ℂ) ^ e)) • Vo l Bs := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hBsdef, eis, Vo]
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul (et * (l : ℂ) ^ e) (Vo l Bs n), ← hVpart n hn, hBsdef]
      simp only [eis, if_neg hn, hinv]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases h : (l : ℤ) ∣ (p.1 : ℤ)
      · simp [h, ch_dvd hl 1 h]
      · simp [h, ch_one_of_not_dvd hl h]

  have hEEmf : MF (e + 1) (N * l) (fun d => ch θ'⁻¹ d * 1) (Bs + (-(et * (l : ℂ) ^ e)) • Vo l Bs) :=
    ((GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) (N * l) _).2.1 _ _ hBsL ((GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) (N * l) _).2.2.1 _ _ hVBs).1).1

  have hprod : ∀ G, MF (e + 1) (N * l) (fun d => ch θ'⁻¹ d * 1) G → MF (2 * e + 1) (N * l) (ch χ⁻¹) (mul FF G) := by
    intro G hG
    have h2 := GlobalTheory.T.modularFormCoeffSeq_mul_and_qExpansion.2 _ _ _ _ _ _ _ hF hG
    have hw : e + (e + 1) = 2 * e + 1 := by ring
    rw [hw] at h2
    refine (GlobalTheory.T.modularFormCoeffSeq_linear_structure (2 * e + 1) (N * l) _).2.2.2.1 _ _ (fun d hd => ?_) h2
    have h1 := ch_ne_zero θ (coprime_left hd)
    have h3 := ch_ne_zero χ (coprime_left hd)
    simp only [ch_one (coprime_right hd), ch_inv, hθ', ch_mul]
    field_simp

  have hhatE : ∀ x, hat φ x = ch θ' l * (hat ⇑θ' x * ((if (l : ℤ) ∣ x then (l : ℂ) else 0) - 1)) := by
    intro x
    rw [(GlobalTheory.T.dirichletCharFiniteFourierTransform_properties).2.1 N l θ' 1 φ hN hl.pos hcop hφ x, ((GlobalTheory.T.dirichletCharFiniteFourierTransform_properties).2.2 l 1 hl).2 rfl x, ch_one hNZ, mul_one]
  have hEn : ∀ n, n ≠ 0 → (eis (e + 1) c₁ (hat φ) fun _ => 1) n =
      ((ch θ' l * (et * (l : ℂ) ^ (e + 1))) • Vo l Bs + (-ch θ' l) • Bs) n := by
    intro n hn
    have hV := hVpart n hn
    have hsplit : ((ch θ' l * (et * (l : ℂ) ^ (e + 1))) • Vo l Bs + (-ch θ' l) • Bs) n =
        ch θ' l * (l : ℂ) * eis (e + 1) c'' (fun x => if (l : ℤ) ∣ x then hat ⇑θ' x else 0) (fun _ => 1) n - ch θ' l * Bs n := by
      rw [hV, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, pow_succ]; ring
    rw [hsplit, hBsdef]
    simp only [eis, if_neg hn, Finset.mul_sum, ← Finset.sum_sub_distrib, hhatE]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> ring
  have hRmf : MF (e + 1) (N * l) (ch φ⁻¹) ((ch θ' l * (et * (l : ℂ) ^ (e + 1))) • Vo l Bs + (-ch θ' l) • Bs) := by
    have h1 := ((GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) (N * l) _).2.1 _ _ ((GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) (N * l) _).2.2.1 (ch θ' l * (et * (l : ℂ) ^ (e + 1))) _ hVBs).1
      ((GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) (N * l) _).2.2.1 (-ch θ' l) _ hBsL).1).1
    refine (GlobalTheory.T.modularFormCoeffSeq_linear_structure (e + 1) (N * l) _).2.2.2.1 _ _ (fun d hd => ?_) h1
    simp only [ch_inv, hφ, ch_one (coprime_right hd), mul_one]
  have hEeq := GlobalTheory.T.modularFormCoeffSeq_eq_of_pos_coeff_eq (e + 1) (N * l) _ _ _ (by omega) (Nat.mul_pos hN hl.pos) hE hRmf hEn

  have hUFF := U_FF e N l he hN hl θ 1 c₀ hF
  have hUV : α * lam B c (mul FF (Vo l Bs)) = θ l * lam B c (mul FF Bs) := by
    rw [← hU _ (hprod _ hVBs), (GlobalTheory.T.coeffHecke_UV_cauchyProduct_identities ℂ l hl.pos).1, hUFF, mul_smul_left, lam_smul]
  have hlamE : lam B c (mul FF (eis (e + 1) c₁ (hat φ) fun _ => 1)) =
      ch θ' l * (et * (l : ℂ) ^ (e + 1)) * lam B c (mul FF (Vo l Bs)) + (-ch θ' l) * lam B c (mul FF Bs) := by
    rw [hEeq, mul_add_right, mul_smul_right, mul_smul_right, lam_add, lam_smul, lam_smul]
  have hB0 : lam B c (mul FF Bs) ≠ 0 := by
    intro h0
    have hV0 : lam B c (mul FF (Vo l Bs)) = 0 := by
      have := hUV; rw [h0, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hα0
    exact hlam (by rw [hlamE, hV0, h0]; ring)
  have hetθ : et * θ l = χ⁻¹ l := by
    have h1 : ch θ (l : ℤ) ≠ 0 := ch_ne_zero θ hlZ
    have h3 : ch χ (l : ℤ) ≠ 0 := ch_ne_zero χ hlZ
    have e1 : θ l = ch θ (l : ℤ) := by simp [ch]
    have e2 : χ⁻¹ l = ch χ⁻¹ (l : ℤ) := by simp [ch]
    rw [e1, e2, het, ch_inv, ch_inv, hθ', ch_mul]
    field_simp
  refine ⟨c'' + (-(et * (l : ℂ) ^ e)) * c'', ?_, ?_⟩
  · rw [hEE]; exact hprod _ hEEmf
  · rw [hEE, mul_add_right, mul_smul_right, lam_add, lam_smul]
    intro h0
    have : (α - (l : ℂ) ^ e * χ⁻¹ l) * lam B c (mul FF Bs) = 0 := by
      rw [← hetθ]
      linear_combination α * h0 + et * (l : ℂ) ^ e * hUV
    rcases mul_eq_zero.mp this with h | h
    · exact hαχ (sub_eq_zero.mp h)
    · exact hB0 h
end GlobalTheory.DepletedValue
