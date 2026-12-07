-- Prove2me | solution 1 for GlobalTheory.T.eigenvector_fixed_by_compact_commuting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:03:03.806603+00:00
-- url     : https://prove2.me/submissions/850039cd-d00f-49a5-8935-e4cda4929f33

import Mathlib
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorFixedByCompactCommuting
import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_a4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorFixedByCompactCommutingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_FockInclK_mul_frame_eq_frame_mul_exp_extMat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d d₁ R S : ℕ) (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) (K θ : Matrix (Fin d) (Fin d) ℂ)
    (K₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (ιH : Matrix (Fin d) (Fin d₁) ℂ) (Cw : Matrix (Fin d) (Ix (R + 1) (S + 1)) ℂ)
    (C₁w : Matrix (Fin d₁) (Ix R S) ℂ) (Y : Mat R S) (x : Fin d → ℂ) (c : ℂ), c ≠ 0 →
    (∀ i, x i = c * (Cw i (.inl r₀) + Cw i (.inr s₀))) → K *ᵥ x = x → Commute K θ →
    θ * Cw = Cw * Jm (R + 1) (S + 1) → (∀ i a, Cw i (skipIx r₀ s₀ a) = (ιH * C₁w) i a) → K * ιH = ιH * K₁ →
    C₁w * NormedSpace.exp Y = K₁ * C₁w → K * Cw = Cw * NormedSpace.exp (extMat r₀ s₀ Y) := by
  first | exact @GlobalTheory.FockInclK.mul_frame_eq_frame_mul_exp_extMat | exact GlobalTheory.FockInclK.mul_frame_eq_frame_mul_exp_extMat | (intros; apply GlobalTheory.FockInclK.mul_frame_eq_frame_mul_exp_extMat <;> assumption)
end _root_.GlobalTheory.T
