-- Prove2me | solution 1 for GlobalTheory.EisAL.atkin_lehner_eis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:57:14.597131+00:00
-- url     : https://prove2.me/submissions/e7740d35-ea95-42a1-9b3c-8e11dea26390

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeFunctionIsModularFormCoeffSeq
import Definitions.hex_94.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumDirectionIndep
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KillsTranslatesSumMulMeanDifferenceEq
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRegularizedEisensteinLatticeTerm
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumSlTwoSmul
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformProperties
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_13.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFormCoeffSeqDirichletTwistLevelMulSq
import Definitions.hex_c3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumDilateStatement
import Definitions.hex_84.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeFunctionDivisibleFirstSubstitutionStatement
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletFourierMixedTwistMultipleStatement
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerEis
import Theorems.hex_6b.hex_7e.Thm_GlobalTheory_EisAL_lat_indep2
import Theorems.hex_55.hex_f8.Thm_GlobalTheory_EisAL_inv_eq_zero_of_parity
import Theorems.hex_a7.hex_a2.Thm_GlobalTheory_EisAL_qs_eq_of_MF
import Theorems.hex_97.hex_00.Thm_GlobalTheory_EisAL_slz_diag
import Theorems.hex_30.hex_ee.Thm_GlobalTheory_EisAL_MF_smul
import Theorems.hex_e8.hex_a2.Thm_GlobalTheory_EisAL_qs_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_bd.Thm_GlobalTheory_EisForm_eis_latF_mf
import Theorems.hex_2e.hex_d4.Thm_GlobalTheory_EisForm_hat_zero
import Theorems.hex_d0.hex_eb.Thm_GlobalTheory_EisForm_latF_kills
import Theorems.hex_6d.hex_80.Thm_GlobalTheory_EisForm_sum_shift
import Theorems.hex_f8.hex_d6.Thm_GlobalTheory_EisM_CharTwist_exists_coeffs
import Theorems.hex_67.hex_35.Thm_GlobalTheory_EisM_hat_eq_sum_std
import Theorems.hex_c1.hex_a6.Thm_GlobalTheory_EisM_isUnit_of_isCoprime
import Theorems.hex_58.hex_52.Thm_GlobalTheory_EisM_lat_smul
import Theorems.hex_18.hex_f3.Thm_GlobalTheory_EisM_slz_props
import Theorems.hex_5c.hex_19.Thm_GlobalTheory_T_dirichletFourier_mixed_twist_multiple
import Theorems.hex_7d.hex_42.Thm_GlobalTheory_T_latticeFunctionDivisibleFirst_substitution
import Theorems.hex_07.hex_40.Thm_GlobalTheory_T_regularizedEisensteinLatticeSum_dilate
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
noncomputable section
open GlobalTheory GlobalTheory.EisAL
namespace GlobalTheory.EisAL
theorem _root_.solution : ∀ (j N l : ℕ) (ω : DirichletCharacter ℂ l) (ν : DirichletCharacter ℂ N) (c₁ c₂ : ℂ) (a₀ b₀ c₀ d₀ : ℤ), N * a₀ * d₀ - l * b₀ * c₀ = 1 → 1 ≤ j → 0 < N → l.Prime → ¬ l ∣ N → MF j (N * l) (fun d => ch ω d * ch ν d) (eis j c₁ (ch ω) (ch ν)) → MF j (N * l) (fun d => ch ω d * ch ν⁻¹ d) (eis j c₂ (fun x => ch ω x * hat ν x) fun _ => 1) → ∃ κ : ℂ, κ ≠ 0 ∧ slz j !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (qs (eis j c₁ (ch ω) (ch ν))) = κ • qs (eis j c₂ (fun x => ch ω x * hat ν x) fun _ => 1) := by
  intro j N l ω ν c₁ c₂ a b c d hdet hj hN hl hlN h1 h2
  haveI : Fact l.Prime := ⟨hl⟩
  have hl0 : 0 < l := hl.pos
  haveI : NeZero l := ⟨hl.ne_zero⟩
  haveI : NeZero N := ⟨hN.ne'⟩
  have hNl : 0 < N * l := Nat.mul_pos hN hl0
  set E₁ := eis j c₁ (ch ω) (ch ν) with hE₁
  set E₂ := eis j c₂ (fun x => ch ω x * hat ν x) (fun _ => 1) with hE₂
  have hν1 : ch ν⁻¹ (-1) = ch ν (-1) := by
    unfold ch
    have e : ν ((-1 : ℤ) : ZMod N) * ν ((-1 : ℤ) : ZMod N) = 1 := by rw [← map_mul]; simp
    rw [MulChar.inv_apply_eq_inv']
    exact inv_eq_of_mul_eq_one_right e
  have hs : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  by_cases hpar : ch ω (-1) * ch ν (-1) = (-1) ^ j
  swap
  · have z1 : qs E₁ = 0 := inv_eq_zero_of_parity j (N * l) _ _ h1.2 (by
      intro h; apply hpar; linear_combination (-1 : ℂ) ^ j * h - (ch ω (-1) * ch ν (-1)) * hs)
    have z2 : qs E₂ = 0 := inv_eq_zero_of_parity j (N * l) _ _ h2.2 (by
      intro h; apply hpar; rw [hν1] at h; linear_combination (-1 : ℂ) ^ j * h - (ch ω (-1) * ch ν (-1)) * hs)
    refine ⟨1, one_ne_zero, ?_⟩
    rw [z1, z2]; funext τ; simp [slz]

  obtain ⟨φ, hφsum, hφtw⟩ := GlobalTheory.EisM.CharTwist.exists_coeffs ω
  have hhat : ∀ x : ℤ, hat φ x = ch ω x := fun x => by rw [hat_eq_sum_std]; exact hφsum _
  have hω0 : ch ω 0 = 0 := by simp only [ch, Int.cast_zero]; exact MulChar.map_zero ω

  obtain ⟨c', hMF', hlat'⟩ := GlobalTheory.EisForm.eis_latF_mf j l N (ch ν) (ch ω) (ch ν) φ hj hl0 hN
    (by rw [hhat, hω0]) (fun x => by simp [ch])
    (fun d hd => by
      have hd' : IsCoprime d (l : ℤ) := by push_cast at hd; exact hd.of_mul_right_left
      have hu : IsUnit (d : ZMod l) := isUnit_of_isCoprime d hd'
      refine ⟨fun y => ?_, fun x => by simp [ch, mul_comm]⟩
      rw [hφtw (d : ZMod l) y hu, mul_comm y]; rfl) hpar
  have hfun : hat φ = ch ω := funext hhat
  rw [hfun] at hMF' hlat'
  rw [mul_comm l N] at hMF'
  have hq1 : qs E₁ = qs (eis j c' (ch ω) (ch ν)) :=
    qs_eq_of_MF j (N * l) _ _ _ hj hNl h1 hMF' (fun n hn => by simp [hE₁, eis, hn])

  have hcop : N.Coprime l := ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlN).symm
  have hcu : IsUnit (c : ZMod N) := isUnit_of_isCoprime c ⟨-(l * b), a * d, by linear_combination hdet⟩
  have hau : IsUnit (a : ZMod l) := isUnit_of_isCoprime a ⟨N * d, -(b * c), by linear_combination hdet⟩
  set φ₂ : ZMod (N * l) → ℂ := fun z => ν (-(c : ZMod N) * ZMod.castHom (Dvd.intro l rfl) (ZMod N) z) *
        φ ((a : ZMod l) * ZMod.castHom (Dvd.intro_left N rfl) (ZMod l) z) with hφ₂
  obtain ⟨⟨C, hC0, hChat0⟩, hφ₂tw0⟩ := GlobalTheory.T.dirichletFourier_mixed_twist_multiple N l ν ω φ a c hN hl0 hcop hhat hφtw hcu hau
  have hChat : ∀ x : ℤ, hat φ₂ x = C * (ch ω x * hat ν x) := hChat0
  have hφ₂tw : ∀ d : ℤ, IsCoprime d (N * l : ℕ) → ∀ y, φ₂ y = ch ω d * ch ν⁻¹ d * φ₂ (y * d) := hφ₂tw0
  have hhat0₂ : hat φ₂ 0 = 0 := by rw [hChat, hω0]; ring
  obtain ⟨c'', hMF'', hlat''⟩ := GlobalTheory.EisForm.eis_latF_mf j (N * l) 1 (fun _ => 1) (fun d => ch ω d * ch ν⁻¹ d)
    (fun _ => 1) φ₂ hj hNl one_pos hhat0₂ (fun _ => rfl)
    (fun d hd => ⟨fun y => hφ₂tw d (by rwa [mul_one] at hd) y, fun x => by simp⟩)
    (by rw [mul_one, hν1]; exact hpar)
  simp only [mul_one] at hMF''
  have hq2 : qs (C⁻¹ • eis j c'' (hat φ₂) fun _ => 1) = qs E₂ :=
    qs_eq_of_MF j (N * l) _ _ _ hj hNl (MF_smul _ _ _ _ _ hMF'') h2 (fun n hn => by
      simp only [hE₂, eis, Pi.smul_apply, smul_eq_mul, if_neg hn, hChat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp)

  set Φ₁ := latF l (ch ν) φ with hΦ₁
  set Ψ := latF (N * l) (fun _ => 1) φ₂ with hΨ
  set K₁ : ℂ := 2 * (-2 * π * Complex.I / l) ^ j / (j - 1).factorial with hK₁
  set K₂ : ℂ := 2 * (-2 * π * Complex.I / ((N * l : ℕ) : ℂ)) ^ j / (j - 1).factorial with hK₂
  have hK₁0 : K₁ ≠ 0 := by
    have : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
    simp [hK₁, Real.pi_ne_zero, Complex.I_ne_zero, this, Nat.factorial_ne_zero]
  have hK₂0 : K₂ ≠ 0 := by
    have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h2 : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
    simp [hK₂, Real.pi_ne_zero, Complex.I_ne_zero, h1, h2, Nat.factorial_ne_zero]
  have hE₁lat : ∀ τ, qs E₁ τ = K₁⁻¹ * lat j 0 l (0, 1) Φ₁ τ := fun τ => by
    rw [hlat' τ, hq1, ← mul_assoc, inv_mul_cancel₀ hK₁0, one_mul]
  have hE₂lat : ∀ τ, lat j 0 (N * l) (0, 1) Ψ τ = K₂ * C * qs E₂ τ := fun τ => by
    have e := hlat'' τ
    have e2 : qs (eis j c'' (hat φ₂) fun _ => 1) τ = C * qs E₂ τ := by
      rw [← hq2, qs_smul, ← mul_assoc, mul_inv_cancel₀ hC0, one_mul]
    rw [e, e2]; push_cast; ring
  let γ₀ : SL(2, ℤ) := ⟨!![a, b; l * c, N * d], by simp [Matrix.det_fin_two]; linear_combination hdet⟩
  have hδ : !![(N : ℤ) * a, b; N * l * c, N * d] = (γ₀ : M2) * !![(N : ℤ), 0; 0, 1] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [γ₀] <;> ring
  have hdet0 : 0 < (γ₀ : M2).det := by rw [γ₀.2]; exact one_pos
  have hdet1 : 0 < (!![(N : ℤ), 0; 0, 1] : M2).det := by simp [Matrix.det_fin_two]; exact_mod_cast hN
  obtain ⟨hcomp, hSL, -⟩ := GlobalTheory.EisM.slz_props j (qs E₁) hj
  refine ⟨(N : ℂ) ^ (j - 1) * K₁⁻¹ * (K₂ * C), by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ this) (inv_ne_zero hK₁0)) (mul_ne_zero hK₂0 hC0), ?_⟩
  rw [hδ, hcomp _ _ hdet0 hdet1]
  funext τ
  have hτ' : 0 < ((N : ℂ) * τ).im := by simp; exact mul_pos (by exact_mod_cast hN) τ.2
  set τ' : ℍ := ⟨(N : ℂ) * τ, hτ'⟩ with hτ'def
  have hout : slz j !![(N : ℤ), 0; 0, 1] (slz j (γ₀ : M2) (qs E₁)) τ = (N : ℂ) ^ (j - 1) * slz j (γ₀ : M2) (qs E₁) τ' := by
    exact slz_diag j N _ τ hτ'
  rw [hout, hSL γ₀ τ', hE₁lat]
  set Φ₁' : ℤ × ℤ → ℂ := fun y => Φ₁ (y.1 * (N * d) - y.2 * (l * c), -(y.1 * b) + y.2 * a) with hΦ₁'
  have htr : ∀ x : ℤ × ℤ, Φ₁' (x.1 * γ₀ 0 0 + x.2 * γ₀ 1 0, x.1 * γ₀ 0 1 + x.2 * γ₀ 1 1) = Φ₁ x := by
    intro x
    simp only [hΦ₁', γ₀]
    simp
    congr 1
    ext
    · simp only; linear_combination x.1 * hdet
    · simp only; linear_combination x.2 * hdet
  rw [GlobalTheory.EisM.lat_smul j l (0, 1) Φ₁ Φ₁' γ₀ τ' htr]
  have hv : ((0 : ℤ) * γ₀ 0 0 + 1 * γ₀ 1 0, (0 : ℤ) * γ₀ 0 1 + 1 * γ₀ 1 1) = ((l : ℤ) * c, (N : ℤ) * d) := by
    simp [γ₀]
  simp only [Prod.fst, Prod.snd] at hv ⊢
  rw [hv, GlobalTheory.T.regularizedEisensteinLatticeSum_dilate j l N _ Φ₁' τ τ' hN rfl]
  have hrow : (fun y : ℤ × ℤ => if (N : ℤ) ∣ y.1 then Φ₁' (y.1 / N, y.2) else 0) = Ψ := by
    funext y; exact GlobalTheory.T.latticeFunctionDivisibleFirst_substitution N l ν φ a b c d hdet hN hl0 y
  rw [hrow]
  have hΨb : ∃ C : ℝ, ∀ x, ‖Ψ x‖ ≤ C := by
    refine ⟨∑ z, ‖φ₂ z‖, fun x => ?_⟩
    simp only [hΨ, latF]
    split_ifs
    · rw [one_mul]
      exact Finset.single_le_sum (f := fun z => ‖φ₂ z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    · simpa using Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) => norm_nonneg (φ₂ z)
  have hKl : Kills (N * l) (0, 1) Ψ := by
    simpa using GlobalTheory.EisForm.latF_kills (N * l) 1 hNl (fun _ => 1) φ₂ (fun _ => rfl) hhat0₂ 0 1 (by simp)
  have hKv : Kills l ((N : ℤ) * ((l : ℤ) * c), (N : ℤ) * d) Ψ := by
    have hsum0 : ∑ y, φ y = 0 := by rw [← GlobalTheory.EisForm.hat_zero, hhat, hω0]
    have hdl : (N : ZMod l) * (a : ZMod l) * (d : ZMod l) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod l)) hdet
      push_cast at this; rw [ZMod.natCast_self] at this; linear_combination this
    intro x
    by_cases h : ((N * l : ℕ) : ℤ) ∣ x.1
    · calc ∑ r ∈ Finset.range l, Ψ (x - (r : ℤ) • ((N : ℤ) * ((l : ℤ) * c), (N : ℤ) * d))
          = ∑ r ∈ Finset.range l, ν (-(c : ZMod N) * (x.2 : ZMod N)) *
              φ ((a : ZMod l) * (x.2 : ZMod l) + (r : ZMod l) * (-1)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [hΨ, latF, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, smul_eq_mul]
            rw [if_pos (by obtain ⟨m, hm⟩ := h; exact ⟨m - r * c, by push_cast at hm ⊢; rw [hm]; ring⟩)]
            simp only [hφ₂, one_mul, map_intCast]
            congr 2
            · push_cast; rw [ZMod.natCast_self]; ring
            · push_cast; linear_combination (-(r : ZMod l)) * hdl
        _ = 0 := by rw [← Finset.mul_sum, GlobalTheory.EisForm.sum_shift l φ _ _ isUnit_one.neg, hsum0, mul_zero]
    · refine Finset.sum_eq_zero fun r _ => ?_
      simp only [hΨ, latF, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, smul_eq_mul]
      rw [if_neg]
      intro h2; apply h
      have h3 : ((N * l : ℕ) : ℤ) ∣ (r : ℤ) * ((N : ℤ) * ((l : ℤ) * c)) := ⟨r * c, by push_cast; ring⟩
      simpa using dvd_add h2 h3
  rw [lat_indep2 j l (N * l) _ (0, 1) Ψ τ hj hl0 hNl hΨb hKv hKl, hE₂lat]
  have hD : (((γ₀ 1 0 : ℤ) : ℂ) * τ' + ((γ₀ 1 1 : ℤ) : ℂ)) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero γ₀ τ'
    simpa [UpperHalfPlane.denom] using this
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
end GlobalTheory.EisAL
