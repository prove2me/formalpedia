-- Prove2me | solution 1 for GlobalTheory.T.hyperbolic_complement_det_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:12.660819+00:00
-- url     : https://prove2.me/submissions/bc69dd26-5df3-49e1-ad8d-b680fc1c4eaf

import Mathlib
import Definitions.hex_56.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementDetNonzero
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_f4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementDetNonzeroStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_54.hex_62.Thm_GlobalTheory_PlaneRecon_recon
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (n n₁ : ℕ) (J : Matrix (Fin n) (Fin n) E) (J₁ : Matrix (Fin n₁) (Fin n₁) E) (x y : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E), n = n₁ + 2 → (∀ i j, σ (J j i) = -J i j) → form σ J x x = 0 → form σ J y y = 0 → form σ J x y = 1 → (∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) → ιᵀ * J * ι.map σ = J₁ → J₁.det ≠ 0 → Matrix.vecMulVec x (J *ᵥ fun i => σ (y i)) - Matrix.vecMulVec y (J *ᵥ fun i => σ (x i)) + ι * (J₁ᵀ)⁻¹ * (J * ι.map σ)ᵀ = 1 := by
  first | exact @GlobalTheory.PlaneRecon.recon | exact GlobalTheory.PlaneRecon.recon | (intros; apply GlobalTheory.PlaneRecon.recon <;> assumption)
end _root_.GlobalTheory.T
