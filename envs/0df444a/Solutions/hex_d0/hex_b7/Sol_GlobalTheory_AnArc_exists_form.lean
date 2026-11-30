-- Prove2me | solution 1 for GlobalTheory.AnArc.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:19:09.220946+00:00
-- url     : https://prove2.me/submissions/d6f7d79f-e03f-46c7-9a16-a64d9a26796c

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_03.hex_64.Thm_GlobalTheory_AnArc_lin_Pw_sub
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
    ∃ B : A.V →ₗ[ℂ] A.V →ₗ[ℂ] ℂ, (∀ v v', B v v' = B v' v) ∧ (∀ v l, B v (l, 0) = 0) ∧
      ∀ w u v, A.lin (bas u) v =
        B v (A.Pw w (bas u)) - 2 * Real.pi * Complex.I * (ofIntVec (fun k => u (.inr k)) ⬝ᵥ Φ v) := by
  let B : A.V →ₗ[ℂ] A.V →ₗ[ℂ] ℂ :=
    Fintype.linearCombination ℂ (fun j => A.lin (bas (Pi.single (.inl j) 1))) ∘ₗ Φ.toLinearMap
  have hE : ∀ w k, A.Pw w (bas (Pi.single (.inl k) 1)) = Φ.symm (Pi.single k 1) := fun w k => by
    rw [LinearEquiv.eq_symm_apply, hΦ]
    funext i
    simp [ofIntVec, mulVec, dotProduct, Pi.single_apply]
  have hB : ∀ k, B (Φ.symm (Pi.single k 1)) = A.lin (bas (Pi.single (.inl k) 1)) := fun k => by simp [B]
  have ext : ∀ {f f' : A.V →ₗ[ℂ] ℂ}, (∀ k, f (Φ.symm (Pi.single k 1)) = f' (Φ.symm (Pi.single k 1))) →
      ∀ v, f v = f' v := fun {f f'} h =>
    LinearMap.congr_fun (((Pi.basisFun ℂ (Fin g)).map Φ.symm).ext fun k => by simpa using h k)
  have key : ∀ w u v, A.lin (bas u) v =
      B v (A.Pw w (bas u)) - 2 * Real.pi * Complex.I * (ofIntVec (fun k => u (.inr k)) ⬝ᵥ Φ v) := fun w u => by
    refine ext (f' := B.flip (A.Pw w (bas u)) - (2 * Real.pi * Complex.I : ℂ) •
      (dotProductBilin ℂ ℂ (ofIntVec (fun k => u (.inr k))) ∘ₗ Φ.toLinearMap)) fun k => ?_
    have h1 := A.lin_Pw_sub w (bas u) (bas (Pi.single (.inl k) 1))
    rw [hEF, hE] at h1
    have h2 : omegaStd u (Pi.single (.inl k) 1) = -u (.inr k) := by simp [omegaStd, Pi.single_apply]
    rw [h2] at h1
    simp [hB, ofIntVec]
    push_cast at h1
    linear_combination h1
  refine ⟨B, fun v v' => ?_, fun v l => ?_, key⟩
  · refine ext (f := B v) (f' := B.flip v) (fun k => ?_) v'
    have h1 := key 0 (Pi.single (.inl k) 1) v
    rw [hE] at h1
    have h2 : ofIntVec (fun j => (Pi.single (.inl k) 1 : Fin g ⊕ Fin g → ℤ) (.inr j)) = 0 := by
      funext j; simp [ofIntVec]
    rw [LinearMap.flip_apply, hB, h1, h2, zero_dotProduct, mul_zero, sub_zero]
  · refine ext (f := B.flip (l, 0)) (f' := 0) (fun k => ?_) v
    rw [LinearMap.flip_apply, hB, lin_apply, (hS _).2 (by simp)]
    simp
end GlobalTheory.AnArc
