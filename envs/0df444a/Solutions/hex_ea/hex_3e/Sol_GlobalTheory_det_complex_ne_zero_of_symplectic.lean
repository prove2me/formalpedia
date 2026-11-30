-- Prove2me | solution 1 for GlobalTheory.det_complex_ne_zero_of_symplectic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:46.093021+00:00
-- url     : https://prove2.me/submissions/7df04652-ddb1-4e10-af29-1656120dd370

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]
namespace GlobalTheory
theorem _root_.solution (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hγ : γ ∈ symplecticGroup l ℝ) :
    ((1 + γ).map Complex.ofRealHom + Complex.I • (J l ℝ * (1 - γ)).map Complex.ofRealHom).det
      ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set G := γ.map Complex.ofRealHom with hG
  have hJ : J l ℂ * J l ℂ = -1 := J_squared l ℂ
  have hγ' : Gᴴ * J l ℂ * G = J l ℂ := by
    have h := congrArg (fun A => A.map Complex.ofRealHom) (SymplecticGroup.mem_iff'.1 hγ)
    simp only [Matrix.map_mul, map_J] at h
    have : Gᴴ = γᵀ.map Complex.ofRealHom := by ext i j; simp [hG]
    rw [this]; exact h
  rw [Matrix.map_mul, map_J, Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _),
    Matrix.map_one _ (map_zero _) (map_one _), ← hG] at hz
  set w := G *ᵥ v with hw
  have hJJ : ∀ x : l ⊕ l → ℂ, J l ℂ *ᵥ (J l ℂ *ᵥ x) = -x := by
    intro x; rw [mulVec_mulVec, hJ, neg_mulVec, one_mulVec]
  have e1 : v + w + Complex.I • (J l ℂ *ᵥ v - J l ℂ *ᵥ w) = 0 := by
    rw [← hz, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, sub_mulVec,
      one_mulVec, mulVec_sub]
  have e2 : J l ℂ *ᵥ v + J l ℂ *ᵥ w + Complex.I • (w - v) = 0 := by
    have := congrArg (fun x => J l ℂ *ᵥ x) e1
    simp only [mulVec_add, mulVec_smul, mulVec_sub, hJJ, mulVec_zero] at this
    rw [← this]; congr 2; abel
  have ev : J l ℂ *ᵥ v = Complex.I • v := by
    ext i
    have a := congrFun e1 i
    have b := congrFun e2 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at a b ⊢
    linear_combination (1 / 2 : ℂ) * b - (Complex.I / 2) * a +
      (1 / 2 : ℂ) * ((J l ℂ *ᵥ v) i - (J l ℂ *ᵥ w) i) * Complex.I_mul_I
  have ew : J l ℂ *ᵥ w = -Complex.I • w := by
    ext i
    have a := congrFun e1 i
    have b := congrFun e2 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at a b ⊢
    linear_combination (1 / 2 : ℂ) * b + (Complex.I / 2) * a -
      (1 / 2 : ℂ) * ((J l ℂ *ᵥ v) i - (J l ℂ *ᵥ w) i) * Complex.I_mul_I
  have key : star w ⬝ᵥ (J l ℂ *ᵥ w) = star v ⬝ᵥ (J l ℂ *ᵥ v) := by
    conv_rhs => rw [← hγ']
    rw [hw, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [ev, ew, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at key
  have key2 : star v ⬝ᵥ v + star w ⬝ᵥ w = 0 := by
    linear_combination Complex.I * key + (star v ⬝ᵥ v + star w ⬝ᵥ w) * Complex.I_mul_I
  open ComplexOrder in
  have := (add_eq_zero_iff_of_nonneg (dotProduct_star_self_nonneg v)
    (dotProduct_star_self_nonneg w)).1 key2
  open ComplexOrder in
  exact hv (dotProduct_star_self_eq_zero.1 this.1)
end GlobalTheory
