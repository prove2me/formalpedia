-- Prove2me | solution 1 for GlobalTheory.AnArc.exists_classical_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:21:33.476262+00:00
-- url     : https://prove2.me/submissions/606e1a81-cb87-4f60-bdf3-c54a4d51e9ec

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_d0.hex_b7.Thm_GlobalTheory_AnArc_exists_form
import Theorems.hex_dc.hex_7c.Thm_GlobalTheory_AnArc_dot_coord_torus
import Theorems.hex_5a.hex_0e.Thm_GlobalTheory_AnArc_H_neg_left
import Theorems.hex_2b.hex_9a.Thm_GlobalTheory_AnArc_H_neg_right
import Theorems.hex_d5.hex_a3.Thm_GlobalTheory_AnArc_L_apply
import Theorems.hex_6f.hex_9e.Thm_GlobalTheory_AnArc_Pw_zero
import Theorems.hex_e4.hex_46.Thm_GlobalTheory_AnArc_orth_ker_iff
import Theorems.hex_f2.hex_68.Thm_GlobalTheory_AnArc_perFactor_eq_exp
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
variable {g : ℕ} {Φ : A.V ≃ₗ[ℂ] (Fin g → ℂ)} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] A.La} {S : Finset (Fin g)}
  {τ : ℂ → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.AnArc
theorem _root_.solution (hEF : ∀ u v, A.EF (bas u) (bas v) = -omegaStd u v)
    (hS : ∀ u, (bas u).y = 0 ↔ ∀ k ∈ S, u (.inr k) = 0)
    (hΦ : ∀ w u, Φ (A.Pw w (bas u)) = τ w *ᵥ ofIntVec (fun k => u (.inr k)) + ofIntVec (fun k => u (.inl k))) :
    ∃ (B : A.V →ₗ[ℂ] A.V →ₗ[ℂ] ℂ) (χ : (Fin g → ℤ) → (Fin g → ℤ) → ℂ), (∀ v v', B v v' = B v' v) ∧
      (∀ v l, B v (l, 0) = 0) ∧ χ 0 0 = 1 ∧ (∀ n m, χ (-n) (-m) = χ n m) ∧ (∀ k ∈ S, χ 0 (Pi.single k 1) = 1) ∧
      ∀ w n m v, Complex.exp (-B (v + A.Pw w (bas (Sum.elim m n))) (v + A.Pw w (bas (Sum.elim m n)))) *
          A.perFactor w (bas (Sum.elim m n)) v =
        χ n m * eC (-((1 : ℕ) : ℂ) * (ofIntVec n ⬝ᵥ (τ w *ᵥ ofIntVec n) / 2 + ofIntVec n ⬝ᵥ Φ v)) *
          Complex.exp (-B v v) := by
  obtain ⟨B, hs, h0, key⟩ := exists_form hEF hS hΦ
  refine ⟨(1 / 2 : ℂ) • B, fun n m => Complex.exp (A.logConst 0 (bas (Sum.elim m n)) -
    B (A.P0 (bas (Sum.elim m n))) (A.P0 (bas (Sum.elim m n))) / 2 +
    Real.pi * Complex.I * (ofIntVec n ⬝ᵥ τ 0 *ᵥ ofIntVec n)), fun v v' => by simp [hs v v'],
    fun v l => by simp [h0], ?_, fun n m => ?_, fun k hk => ?_, fun w n m v => ?_⟩
  · have : (Sum.elim 0 0 : Fin g ⊕ Fin g → ℤ) = 0 := by funext s; cases s <;> rfl
    simp [this, logConst, ofIntVec_zero]
  · have : (Sum.elim (-m) (-n) : Fin g ⊕ Fin g → ℤ) = -Sum.elim m n := by funext s; cases s <;> rfl
    simp [this, logConst, ofIntVec_neg, A.chi_neg, A.psi_neg, H_neg_left, H_neg_right, mulVec_neg]
  · obtain ⟨hy, hl⟩ := (A.orth_ker_iff (bas (Sum.elim (Pi.single k 1) 0))).1 fun v' hv' => by
      obtain ⟨u, rfl⟩ := bas.surjective v'
      simp [hEF, omegaStd, Pi.single_apply, (hS u).1 hv' k hk]
    beta_reduce
    generalize bas (Sum.elim (Pi.single k 1) 0) = la at hy hl
    have hP : A.P0 la = ((A.P0 la).1, 0) := Prod.ext rfl (by simp [hy, hl])
    rw [hP, h0]
    simp [logConst, hy, hl, ofIntVec_zero]
  · set u : Fin g ⊕ Fin g → ℤ := Sum.elim m n with hu
    have hN : ∀ v, B v (A.N (bas u)) = 0 := fun v => h0 v _
    have hPw : ∀ v, B v (A.Pw w (bas u)) = B v (A.P0 (bas u)) := fun v => by
      rw [Pw_apply, map_add, map_smul, hN, smul_zero, add_zero]
    have hPP : B (A.Pw w (bas u)) (A.Pw w (bas u)) = B (A.P0 (bas u)) (A.P0 (bas u)) := by
      rw [hPw, hs, hPw]
    have hq : ofIntVec n ⬝ᵥ Φ (A.N (bas u)) = 2 * A.q (bas u).y := by
      have h1 : ofIntVec n ⬝ᵥ Φ (A.N (bas u)) = (A.N (bas u)).1 (bas u).y := dot_coord_torus hEF hS hΦ u _
      rw [h1, N_fst_apply, ← two_mul_q]
      push_cast
      rfl
    have hτ : ofIntVec n ⬝ᵥ τ w *ᵥ ofIntVec n = ofIntVec n ⬝ᵥ τ 0 *ᵥ ofIntVec n + w * (2 * A.q (bas u).y) := by
      have h1 : Φ (A.Pw w (bas u)) = τ w *ᵥ ofIntVec n + ofIntVec m := hΦ w u
      have h2 : Φ (A.Pw 0 (bas u)) = τ 0 *ᵥ ofIntVec n + ofIntVec m := hΦ 0 u
      rw [Pw_zero] at h2
      rw [Pw_apply, map_add, map_smul, h2] at h1
      have h3 := congrArg (ofIntVec n ⬝ᵥ ·) h1
      simp only [dotProduct_add, dotProduct_smul, hq, smul_eq_mul] at h3
      linear_combination -h3
    have hk : A.lin (bas u) v =
      B v (A.Pw w (bas u)) - 2 * Real.pi * Complex.I * (ofIntVec n ⬝ᵥ Φ v) := key w u v
    rw [perFactor_eq_exp, L_apply, eC, hk, hτ]
    simp only [← Complex.exp_add]
    congr 1
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hPP, hs (A.Pw w (bas u)) v, logConst]
    push_cast
    ring
end GlobalTheory.AnArc
