-- Prove2me | solution 1 for GlobalTheory.AnArc.theta_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:23.766272+00:00
-- url     : https://prove2.me/submissions/18e3af5d-6d18-4779-a730-94eb783905f3

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_0c.hex_ae.Thm_GlobalTheory_ThetaCompare_exists_half_char_of_even
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_ThetaCompare_char_eq_of_thetaChar_eq_mul
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_ThetaCompare_thetaCharOff_congr
import Theorems.hex_ba.hex_74.Thm_GlobalTheory_AnArc_IsConvLine_BwMat_posDef
import Theorems.hex_ed.hex_59.Thm_GlobalTheory_AnArc_coord_Pw_of_basis
import Theorems.hex_5e.hex_0d.Thm_GlobalTheory_AnArc_tau_col_eq
import Theorems.hex_5b.hex_c5.Thm_GlobalTheory_AnArc_tau_mem_siegelH
import Theorems.hex_fe.hex_4c.Thm_GlobalTheory_AnArc_exists_classical_law
import Theorems.hex_84.hex_03.Thm_GlobalTheory_AnArc_eq_mul_thetaCharOff
import Theorems.hex_26.hex_dd.Thm_GlobalTheory_AnArc_Sum_add_period
import Theorems.hex_7b.hex_59.Thm_GlobalTheory_AnArc_differentiable_Sum
import Theorems.hex_42.hex_2f.Thm_GlobalTheory_AnArc_exists_Sum_ne_zero
import Theorems.hex_34.hex_0e.Thm_GlobalTheory_AnArc_summable_term
import Theorems.hex_e5.hex_ae.Thm_GlobalTheory_CanTh_thetaChar_eq_theta
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_3e.hex_d9.Thm_GlobalTheory_multiplier_add_of_ne_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_a2.hex_85.Thm_GlobalTheory_thetaLevelChar_one
import Theorems.hex_9f.hex_b2.Thm_ReciprocityTheory_PTheta_eC_neg_half_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.AnArc
open ThetaCompare
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O}
namespace GlobalTheory.AnArc
theorem _root_.solution (A : AnArc O) {T₀ : ℝ} (hT : A.IsConvLine T₀) {g : ℕ} (h₀ : A.V ≃ₗ[ℂ] (Fin g → ℂ))
    {th : (Fin A.gB → ℂ) → ℂ} (hth : th ∈ A.Theta 1 0) (hne : th ≠ 0)
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] A.La) (hEF : ∀ u v, A.EF (bas u) (bas v) = -omegaStd u v)
    (S : Finset (Fin g)) (hS : ∀ u, (bas u).y = 0 ↔ ∀ k ∈ S, u (.inr k) = 0)
    (h : Matrix (Fin g) (Fin g) ℂ) (τ : ℂ → Matrix (Fin g) (Fin g) ℂ)
    (hP : ∀ w k, h *ᵥ h₀ (A.Pw w (bas (Pi.single (.inl k) 1))) = Pi.single k 1 ∧
      h *ᵥ h₀ (A.Pw w (bas (Pi.single (.inr k) 1))) = τ w *ᵥ Pi.single k 1) :
    IsUnit h ∧ (∀ w : ℂ, T₀ < w.im → (τ w).IsSymm ∧ ((τ w).map Complex.im).PosDef) ∧
    ∃ c₁ c₂ : Fin g → ℂ, (∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2) ∧ (∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2) ∧ (∀ k ∈ S, c₁ k = 0) ∧
      (∃ (Q : A.V → ℂ) (κ : ℂ),
        (∃ B : A.V →ₗ[ℂ] A.V →ₗ[ℂ] ℂ, (∀ v v', B v v' = B v' v) ∧ ∀ v, Q v = B v v) ∧
        Differentiable ℂ Q ∧ Q 0 = 0 ∧ κ ≠ 0 ∧
        (∀ w : ℂ, T₀ < w.im → ∀ v,
          A.Sum 1 0 th w v = κ * Complex.exp (Q v) * thetaChar (τ w) c₁ c₂ (h *ᵥ h₀ v)) ∧
        ∀ (w : ℂ) v, th v.2 = κ * Complex.exp (Q v) * thetaCharOff S (τ w) c₁ c₂ (h *ᵥ h₀ v)) ∧
      ∀ c₁' c₂' : Fin g → ℂ, (∀ k, c₁' k = 0 ∨ c₁' k = 1 / 2) → (∀ k, c₂' k = 0 ∨ c₂' k = 1 / 2) →
        ∀ w₁ : ℂ, T₀ < w₁.im → ∀ f : A.V → ℂ, Differentiable ℂ f → (∀ v, f v ≠ 0) →
          (∀ v, A.Sum 1 0 th w₁ v = f v * thetaChar (τ w₁) c₁' c₂' (h *ᵥ h₀ v)) → c₁' = c₁ ∧ c₂' = c₂ := by
  have hu : IsUnit h := mulVec_surjective_iff_isUnit.1 fun z =>
    ⟨∑ k, z k • h₀ (A.Pw 0 (bas (Pi.single (.inl k) 1))), by
      simp only [mulVec_sum, mulVec_smul, fun k => (hP 0 k).1]
      exact (pi_eq_sum_univ' z).symm⟩
  let Φ : A.V ≃ₗ[ℂ] (Fin g → ℂ) := h₀.trans (LinearEquiv.ofBijective h.mulVecLin
    ⟨mulVec_injective_iff_isUnit.2 hu, mulVec_surjective_iff_isUnit.2 hu⟩)
  have eΦ : ∀ v, h *ᵥ h₀ v = Φ v := fun _ => rfl
  simp only [eΦ] at hP ⊢
  clear_value Φ
  have hΦ := fun w u => coord_Pw_of_basis (bas := bas) Φ.toLinearMap (hP w) u
  simp only [LinearEquiv.coe_coe] at hΦ
  have hτ : ∀ w : ℂ, T₀ < w.im → τ w ∈ SiegelH (Fin g) := fun w hw =>
    tau_mem_siegelH hEF hS hΦ (hT.BwMat_posDef hw)
  obtain ⟨B, χ, hs, hB0, hχ0, hχn, hχS, law⟩ := exists_classical_law hEF hS hΦ
  have hQ : Differentiable ℂ fun v => B v v := by
    let B' : A.V →L[ℂ] A.V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (A.V →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ B)
    exact B'.differentiable.clm_apply differentiable_id
  have hΦd : Differentiable ℂ Φ.symm := Φ.symm.toContinuousLinearEquiv.differentiable
  let F : ℂ → (Fin g → ℂ) → ℂ := fun w z =>
    Complex.exp (-B (Φ.symm z) (Φ.symm z)) * A.Sum 1 0 th w (Φ.symm z)
  have hSF : ∀ w v, A.Sum 1 0 th w v = Complex.exp (B v v) * F w (Φ v) := fun w v => by
    simp only [F, LinearEquiv.symm_apply_apply, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul]
  have hF0 : ∀ w : ℂ, T₀ < w.im → F w ≠ 0 := fun w hw h0 => by
    obtain ⟨v, hv⟩ := A.exists_Sum_ne_zero one_ne_zero 0 hne fun z => summable_term hT one_ne_zero hth hw (0, z)
    exact hv (by rw [hSF, h0, Pi.zero_apply, mul_zero])
  have hFd : ∀ w : ℂ, T₀ < w.im → Differentiable ℂ (F w) := fun w hw =>
    (hQ.comp hΦd).neg.cexp.mul ((differentiable_Sum hT one_ne_zero hth hw).comp hΦd)
  have hFl : ∀ w n m z, F w (z + τ w *ᵥ ofIntVec n + ofIntVec m) =
      χ n m * eC (-((1 : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ w *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ z)) * F w z := by
    intro w n m z
    obtain ⟨v, rfl⟩ := Φ.surjective z
    have e : Φ v + τ w *ᵥ ofIntVec n + ofIntVec m = Φ (v + A.Pw w (bas (Sum.elim m n))) := by
      rw [map_add, hΦ, add_assoc]; rfl
    simp only [e, F, LinearEquiv.symm_apply_apply]
    rw [A.Sum_add_period hth, pow_one, ← mul_assoc, law, mul_assoc]
  have hw₀ : T₀ < (((T₀ + 1 : ℝ) : ℂ) * Complex.I).im := by simp
  obtain ⟨a, b, ha, hb, hab⟩ := exists_half_char_of_even
    (multiplier_add_of_ne_zero (hτ _ hw₀).1 (hF0 _ hw₀) (hFl _)) hχ0 hχn
  have haS : ∀ k ∈ S, a k = 0 := fun k hk => (ha k).resolve_right fun h2 => by
    have h1 := hχS k hk
    have h3 : ofRealVec a ⬝ᵥ ofIntVec (Pi.single k 1) - ofRealVec b ⬝ᵥ ofIntVec 0 = -((-1 : ℤ) : ℂ) / 2 := by
      simp [ofRealVec, ofIntVec, dotProduct, Pi.single_apply, h2]
    rw [hab, h3, eC_neg_half_int] at h1
    norm_num at h1
  have hc : ∀ w : ℂ, T₀ < w.im → ∃ c : ℂ, ∀ v, A.Sum 1 0 th w v =
      c * Complex.exp (B v v) * thetaChar (τ w) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (Φ v) := fun w hw => by
    have hmem : F w ∈ thetaLevelChar a b 1 (τ w) :=
      ⟨hFd w hw, fun n m z => by rw [hFl, hab, Nat.cast_one, one_mul]⟩
    rw [thetaLevelChar_one (hτ w hw), Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, fun v => ?_⟩
    rw [hSF, ← hc, CanTh.thetaChar_eq_theta, Pi.smul_apply, smul_eq_mul]
    ring
  choose c hc using hc
  have hoff : ∀ (w : ℂ) (hw : T₀ < w.im) (w' : ℂ) v, th v.2 =
      c w hw * Complex.exp (B v v) * thetaCharOff S (τ w') (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (Φ v) := by
    intro w hw w' v
    rw [thetaCharOff_congr (fun k hk => by simp [haS k hk]) (fun k hk i => tau_col_eq hS hΦ w' w hk i)]
    refine eq_mul_thetaCharOff hEF hS hΦ (summable_term hT one_ne_zero hth hw v) (hτ w hw) haS fun l => ?_
    rw [hc w hw]
    simp only [map_add, LinearMap.add_apply, hB0, hs (l, 0) v, add_zero]
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hne
  have hcc : ∀ w hw, c w hw = c _ hw₀ := fun w hw => by
    have h1 := hoff w hw 0 (0, z₀)
    have h2 := hoff _ hw₀ 0 (0, z₀)
    rw [mul_assoc] at h1 h2
    exact mul_right_cancel₀ (right_ne_zero_of_mul (h1 ▸ hz₀)) (h1.symm.trans h2)
  have hκ : c _ hw₀ ≠ 0 := fun h0 => hz₀ (by
    have := hoff _ hw₀ 0 (0, z₀)
    rwa [h0, zero_mul, zero_mul] at this)
  have half : ∀ {a : Fin g → ℝ}, (∀ k, a k = 0 ∨ a k = 1 / 2) → ∀ k, (a k : ℂ) = 0 ∨ (a k : ℂ) = 1 / 2 :=
    fun ha k => (ha k).imp (fun h => by simp [h]) fun h => by simp [h]
  refine ⟨hu, hτ, fun i => a i, fun i => b i, half ha, half hb, fun k hk => by simp [haS k hk],
    ⟨fun v => B v v, c _ hw₀, ⟨B, hs, fun _ => rfl⟩, hQ, by simp, hκ, fun w hw v => by rw [hc w hw, hcc],
      hoff _ hw₀⟩, fun c₁' c₂' h1 h2 w₁ hw₁ f hf hf0 hfS => ?_⟩
  refine char_eq_of_thetaChar_eq_mul (hτ w₁ hw₁) (half ha) (half hb) h1 h2
    (ρ := fun z => (c _ hw₀)⁻¹ * Complex.exp (-B (Φ.symm z) (Φ.symm z)) * f (Φ.symm z))
    (((hQ.comp hΦd).neg.cexp.const_mul _).mul (hf.comp hΦd))
    (mul_ne_zero (mul_ne_zero (inv_ne_zero hκ) (Complex.exp_ne_zero _)) (hf0 _)) fun z => ?_
  obtain ⟨v, rfl⟩ := Φ.surjective z
  have h3 := hfS v
  rw [hc w₁ hw₁, hcc] at h3
  simp only [LinearEquiv.symm_apply_apply]
  rw [mul_assoc, ← h3, Complex.exp_neg]
  have := Complex.exp_ne_zero (B v v)
  field_simp
end GlobalTheory.AnArc
