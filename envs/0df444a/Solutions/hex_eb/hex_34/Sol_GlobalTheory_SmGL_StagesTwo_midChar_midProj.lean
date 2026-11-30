-- Prove2me | solution 1 for GlobalTheory.SmGL.StagesTwo.midChar_midProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:25:45.84673+00:00
-- url     : https://prove2.me/submissions/9c2f0c90-9860-44e3-a715-2dfd01737335

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a7.hex_2b.Thm_GlobalTheory_SmGL_deltaHalf_two
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_SmGL_det_parab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
omit [Fintype n]
namespace GlobalTheory.SmGL.StagesTwo
theorem _root_.solution {β : Type} [Fintype β] [LinearOrder β] {m' : β → Type} [∀ j, Fintype (m' j)]
    [∀ j, DecidableEq (m' j)] [Fintype n] (h : a ⊕ b ≃ n) (ψ : (Σ j, m' j) ≃ b) (q : mid k h ψ) :
    midChar k ψ (midProj k h ψ q) =
      deltaHalf k (Two a b) (leviProj k (two h) (midIncl k h ψ q)) * deltaHalf k m' (leviProj k ψ (midSnd k h ψ q)) := by
  show deltaHalf k (Two a b) (leviTwo k a b ((blocks k h (midIncl k h ψ q)).1,
    leviEmb k ψ (leviProj k ψ (midSnd k h ψ q)))) * _ = _
  have e : leviProj k (two h) (midIncl k h ψ q) = leviTwo k a b (blocks k h (midIncl k h ψ q)) :=
    (MulEquiv.apply_symm_apply _ _).symm
  rw [e, deltaHalf_two, deltaHalf_two, det_leviEmb, ← det_parab k ψ (midSnd k h ψ q)]
  rfl
end GlobalTheory.SmGL.StagesTwo
