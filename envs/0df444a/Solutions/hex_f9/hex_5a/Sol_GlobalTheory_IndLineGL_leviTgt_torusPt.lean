-- Prove2me | solution 1 for GlobalTheory.IndLineGL.leviTgt_torusPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:44.573904+00:00
-- url     : https://prove2.me/submissions/30e52efd-9326-4081-a003-f39f566918eb

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Theorems.hex_7d.hex_a5.Thm_GlobalTheory_IndLineGL_leviTgt_apply
import Theorems.hex_5a.hex_77.Thm_GlobalTheory_IndLineGL_torusPt_zero
import Theorems.hex_a5.hex_35.Thm_GlobalTheory_IndLineGL_torusPt_one
import Theorems.hex_d4.hex_6e.Thm_GlobalTheory_IndLineGL_torusPt_two
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL
theorem _root_.solution {m : ℕ} {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] (σ₁ : Representation ℂ (GL (Fin m) k) P₁)
    (ξ₁ ξ₂ : kˣ →* ℂˣ) (t₁ t₂ : kˣ) (y : P₁) :
    leviTgt σ₁ ξ₁ ξ₂ (torusPt k m t₁ t₂) y = ((ξ₁ t₁ * ξ₂ t₂ : ℂˣ) : ℂ) • y := by
  rw [leviTgt_apply, torusPt_zero, torusPt_one, torusPt_two, Matrix.GeneralLinearGroup.det_scalar,
    Matrix.GeneralLinearGroup.det_scalar]
  have h1 : σ₁ (1 : GL (Fin m) k) y = y := by rw [map_one]; rfl
  have hc0 : Fintype.card (Fin (blk3 m 0)) = 1 := by convert Fintype.card_fin (blk3 m 0) using 1 <;> rfl
  have hc2 : Fintype.card (Fin (blk3 m 2)) = 1 := by convert Fintype.card_fin (blk3 m 2) using 1 <;> rfl
  rw [hc0, hc2, pow_one, pow_one]
  exact congrArg _ h1
end GlobalTheory.IndLineGL
