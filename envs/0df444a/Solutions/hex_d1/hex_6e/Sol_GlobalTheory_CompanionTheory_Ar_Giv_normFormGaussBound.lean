-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.normFormGaussBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:44.338134+00:00
-- url     : https://prove2.me/submissions/d08fd9b7-48b2-430e-acae-4b51ac967205

import Mathlib
import Definitions.hex_79.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormFormGaussBound
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
import Definitions.hex_b7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormFormGaussBoundHolds
import Theorems.hex_b3.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isIntegral_pow_mul_of_subring
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_d0.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_injective_chart_9e5bcd92a30d
import Theorems.hex_ef.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_ne_zero_of_generic_5326028a3b37
import Theorems.hex_e4.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_coeff_mem_of_dehom_coeff_mem_6044917e2575
import Theorems.hex_5d.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_inv_natCast_mem_02e5e9b6c5bc
import Theorems.hex_df.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_padicValRat_nonneg_of_mem_155d10bf037c
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9d.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_dehom_64a79d99dae7
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : NormFormGaussBound.Statement := by
  intro Ω _ _ D l P _ hP hgen p hp j K d x c hchom hcp hint μ
  classical
  have := Fact.mk hp
  have hl := DehomCharpolyForms.ne_zero_of_generic hgen
  set n := Module.finrank P Ω with hn
  set f := LinearMap.charpoly (Algebra.lmul P Ω x) with hf

  have h0 : algebraMap P Ω (f.coeff 0) = aeval (fun i => l i / l j) (c n) := by
    have := congrArg (fun g => Polynomial.coeff g 0) hcp
    simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at this
    rw [this, Finset.sum_eq_single n]
    · simp
    · intro b hb hbn
      have : b < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hbn
      rw [if_neg (by omega)]
    · intro h
      simp at h

  have hdet := LinearMap.det_eq_sign_charpoly_coeff (Algebra.lmul P Ω x)
  rw [← Algebra.norm_apply, ← hf] at hdet
  have hc0 : f.coeff 0 = (-1) ^ n * Algebra.norm P x := by
    rw [hdet, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

  let V := (Rat.padicValuation p).valuationSubring
  let σ := {i // i ≠ j}
  have hmemP : ∀ i, l i / l j ∈ P := fun i => hP ▸ IntermediateField.subset_adjoin ℚ _ ⟨i, j, hl j, rfl⟩
  let tP : σ → P := fun i => ⟨l i / l j, hmemP i⟩
  let ω : σ → Ω := fun i => l i / l j
  let _ : Algebra (MvPolynomial σ V) (MvPolynomial σ ℚ) := MvPolynomial.algebraMvPolynomial
  let ψP : MvPolynomial σ V →+* P :=
    (aeval tP : MvPolynomial σ ℚ →ₐ[ℚ] P).toRingHom.comp (algebraMap (MvPolynomial σ V) (MvPolynomial σ ℚ))
  let _ : Algebra (MvPolynomial σ V) P := ψP.toAlgebra
  let _ : Algebra (MvPolynomial σ V) Ω := (P.val.toRingHom.comp ψP).toAlgebra
  have _ : IsScalarTower (MvPolynomial σ V) P Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let fA : MvPolynomial σ ℚ →ₐ[MvPolynomial σ V] Ω :=
    { (aeval ω : MvPolynomial σ ℚ →ₐ[ℚ] Ω).toRingHom with
      commutes' := fun r => by
        show aeval ω _ = P.val (aeval tP _)
        exact (DFunLike.congr_fun (comp_aeval (f := tP) P.val) _).symm }
  have hfA : ∀ G, fA G = aeval ω G := fun _ => rfl
  have hinj : Function.Injective fA := by
    intro a b hab
    exact DehomCharpolyForms.injective_chart hgen j (by rw [← hfA, ← hfA]; exact hab)
  have halg : ∀ r, algebraMap (MvPolynomial σ V) Ω r =
      aeval ω (map (algebraMap V ℚ) r) := fun r => ((fA.commutes r).symm.trans (hfA _)).trans rfl

  let ν₀ : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  let W : MvPolynomial σ V := monomial ν₀ 1
  let w : Ω := algebraMap (MvPolynomial σ V) Ω W
  have hwq : aeval ω (monomial ν₀ (1 : ℚ)) = w := by
    show _ = algebraMap (MvPolynomial σ V) Ω W
    rw [halg]
    simp [W, map_monomial]
  have hX : ∀ i : σ, algebraMap (MvPolynomial σ V) Ω (X i) = l i / l j := by
    intro i
    rw [halg]
    simp [ω]
  have hcut : ∀ k : σ, ∃ r, algebraMap (MvPolynomial σ V) Ω r * (l k / l j) = w := by
    intro k
    refine ⟨monomial (ν₀ - Finsupp.single k 1) 1, ?_⟩
    rw [← hX k, ← map_mul]
    show _ = algebraMap (MvPolynomial σ V) Ω W
    congr 1
    have hν : (ν₀ - Finsupp.single k 1) + Finsupp.single k 1 = ν₀ :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by simp [ν₀]))
    show monomial (ν₀ - Finsupp.single k 1) 1 * monomial (Finsupp.single k 1) 1 = monomial ν₀ 1
    rw [monomial_mul, hν, one_mul]
  have hratio : ∀ i, ∃ r, algebraMap (MvPolynomial σ V) Ω r = l i / l j := by
    intro i
    by_cases h : i = j
    · subst h
      exact ⟨1, by rw [map_one, div_self (hl i)]⟩
    · exact ⟨X ⟨i, h⟩, hX ⟨i, h⟩⟩
  have hinv : ∀ k, ∃ r, algebraMap (MvPolynomial σ V) Ω r = w * (l j / l k) := by
    intro k
    by_cases h : k = j
    · subst h
      exact ⟨W, by rw [div_self (hl k), mul_one]⟩
    · obtain ⟨r, hr⟩ := hcut ⟨k, h⟩
      refine ⟨r, ?_⟩
      rw [← hr]
      have h1 := hl k
      have h2 := hl j
      show _ = algebraMap (MvPolynomial σ V) Ω r * (l k / l j) * (l j / l k)
      field_simp

  have hR : ∀ a ∈ Subring.closure ({z | ∃ i k, z = l i / l k} ∪ {z | ∃ r : ℕ, ¬ p ∣ r ∧ z = (r : Ω)⁻¹}),
      ∃ e : ℕ, ∃ r : MvPolynomial σ V, algebraMap (MvPolynomial σ V) Ω r = w ^ e * a := by
    intro a ha
    induction ha using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨i, k, rfl⟩ | ⟨r, hr, rfl⟩
      · obtain ⟨r1, h1⟩ := hratio i
        obtain ⟨r2, h2⟩ := hinv k
        refine ⟨1, r1 * r2, ?_⟩
        rw [map_mul, h1, h2, pow_one]
        have h3 := hl k
        have h4 := hl j
        field_simp
      · refine ⟨0, C ⟨(r : ℚ)⁻¹, DehomNormPIntegral.inv_natCast_mem hr⟩, ?_⟩
        rw [halg]
        simp
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨e1, r1, h1⟩ := ha
      obtain ⟨e2, r2, h2⟩ := hb
      refine ⟨e1 + e2, W ^ e2 * r1 + W ^ e1 * r2, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, h1, h2]
      show w ^ e2 * _ + w ^ e1 * _ = _
      ring
    | neg a _ ha =>
      obtain ⟨e1, r1, h1⟩ := ha
      exact ⟨e1, -r1, by rw [map_neg, h1]; ring⟩
    | mul a b _ _ ha hb =>
      obtain ⟨e1, r1, h1⟩ := ha
      obtain ⟨e2, r2, h2⟩ := hb
      exact ⟨e1 + e2, r1 * r2, by rw [map_mul, h1, h2]; ring⟩
  obtain ⟨e, hu'⟩ := isIntegral_pow_mul_of_subring (A := MvPolynomial σ V) _ w ⟨W, rfl⟩ hR
    ((mem_integralClosure_iff _ _).mp hint)

  have hN : IsIntegral (MvPolynomial σ V) (algebraMap P Ω (Algebra.norm P (w ^ e * ((p : Ω) ^ K * x)))) :=
    (Algebra.isIntegral_norm P hu').algebraMap
  let sP : P := (algebraMap (MvPolynomial σ V) P W) ^ e * (p : P) ^ K
  have hsP : algebraMap P Ω sP = w ^ e * (p : Ω) ^ K := by
    simp only [sP, map_mul, map_pow, map_natCast]
    rfl
  have hnorm : algebraMap P Ω (Algebra.norm P (w ^ e * ((p : Ω) ^ K * x))) =
      (w ^ e * (p : Ω) ^ K) ^ n * algebraMap P Ω (Algebra.norm P x) := by
    rw [← mul_assoc, ← hsP, map_mul, Algebra.norm_algebraMap, map_mul, map_pow]
  set G := PullFormsGeneric.dehom j (c n) with hGdef
  have hdeh : aeval ω G = aeval (fun i => l i / l j) (c n) := by
    rw [hGdef, PullFormsGeneric.aeval_dehom]
    refine congrArg (fun g => aeval g (c n)) (funext fun i => ?_)
    split_ifs with h
    · subst h
      exact (div_self (hl _)).symm
    · rfl
  let E : MvPolynomial σ ℚ := monomial ((e * n) • ν₀) ((p : ℚ) ^ (n * K)) * G
  have hEval : fA E = (-1) ^ n * algebraMap P Ω (Algebra.norm P (w ^ e * ((p : Ω) ^ K * x))) := by
    have hmon : (monomial ((e * n) • ν₀) ((p : ℚ) ^ (n * K)) : MvPolynomial σ ℚ) =
        C ((p : ℚ) ^ (n * K)) * (monomial ν₀ (1 : ℚ)) ^ (e * n) := by
      rw [monomial_pow, one_pow, C_mul_monomial, mul_one]
    rw [hfA, map_mul, hmon, map_mul, aeval_C, map_pow (aeval ω), hwq, hdeh, ← h0, hc0, hnorm]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hEint : IsIntegral (MvPolynomial σ V) E := by
    refine (isIntegral_algHom_iff fA hinj).mp ?_
    rw [hEval]
    exact (isIntegral_one.neg.pow n).mul hN
  have hEc : ∀ ν, E.coeff ν ∈ V.toSubring := by
    intro ν
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hEint ν)
    rw [← hy]
    exact y.2
  have hF : (C ((p : ℚ) ^ (n * K)) * c n).IsHomogeneous d := by
    simpa using (isHomogeneous_C (Fin (D + 1)) ((p : ℚ) ^ (n * K))).mul hchom
  have hG : ∀ ν, (PullFormsGeneric.dehom j (C ((p : ℚ) ^ (n * K)) * c n)).coeff ν ∈ V.toSubring := by
    intro ν
    have h1 : PullFormsGeneric.dehom j (C ((p : ℚ) ^ (n * K)) * c n) = C ((p : ℚ) ^ (n * K)) * G := by
      simp [PullFormsGeneric.dehom, hGdef]
    have h2 := hEc ((e * n) • ν₀ + ν)
    rw [coeff_monomial_mul] at h2
    rw [h1, coeff_C_mul]
    exact h2
  have hm := DehomNormPIntegral.coeff_mem_of_dehom_coeff_mem hgen j hF V.toSubring hG μ
  rw [coeff_C_mul] at hm
  have hv := DehomNormPIntegral.padicValRat_nonneg_of_mem hm
  by_cases hc : (c n).coeff μ = 0
  · rw [hc, padicValRat.zero]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [padicValRat.mul (pow_ne_zero _ hp0) hc, padicValRat.pow _, padicValRat.self hp.one_lt] at hv
    push_cast at hv ⊢
    linarith
end GlobalTheory.CompanionTheory.Ar.Giv
