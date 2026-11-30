-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_PCount_BI_F__surjective_db7dce2c07cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:58:35.110451+00:00
-- url     : https://prove2.me/submissions/564393ce-0077-4d41-8af1-c23d8f62be87

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
import Theorems.hex_01.hex_bd.Thm_P2M_Formalism_L2_SG_Pf_PCount_BI_F__mk_678d66023121

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Submodule
variable {E : Type} [CommRing E] (R : Subring E)
variable {R}
variable {C₁ C₂ : Type} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  {α₁ : C₁ →ₗ[R] Qt R} {α₂ : C₂ →ₗ[R] Qt R} {β₁ : C₁} {β₂ : C₂} {u : E} (hu : IsUnit u)
  (hb₁ : α₁ β₁ + (Rs R).mkQ u = 0) (hb₂ : α₂ β₂ + (Rs R).mkQ u = 0)
namespace Formalism.L2.SG.Pf.PCount.BI
theorem _root_.solution : Function.Surjective (Fψ hu hb₁ hb₂) := by
  intro Ψ
  obtain ⟨e, he, hl⟩ := Ψ
  have hl0 : ∀ v, lamG α₂ β₂ u hb₂ hu (e.toLinearMap v) = lamG α₁ β₁ u hb₁ hu v := hl
  have hl1 : ∀ v, lamG α₁ β₁ u hb₁ hu (e.symm.toLinearMap v) = lamG α₂ β₂ u hb₂ hu v := by
    intro v
    have h := hl (e.symm v)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have he0 : e.toLinearMap (eG α₁ β₁ u hb₁) = eG α₂ β₂ u hb₂ := he
  have he1 : e.symm.toLinearMap (eG α₂ β₂ u hb₂) = eG α₁ β₁ u hb₁ := by
    show e.symm _ = _
    rw [LinearEquiv.symm_apply_eq]
    exact he.symm
  have hinv1 : ∀ x, Phi hu e.symm.toLinearMap hl1 (Phi hu e.toLinearMap hl0 x) = x := by
    intro x
    refine uniq_N (β₂ := β₁) (hb₂ := hb₁) hu ?_ ?_
    · rw [Phi_mk, Phi_mk]
      exact e.symm_apply_apply _
    · rw [Phi_snd, Phi_snd]
  have hinv2 : ∀ y, Phi hu e.toLinearMap hl0 (Phi hu e.symm.toLinearMap hl1 y) = y := by
    intro y
    refine uniq_N (β₂ := β₂) (hb₂ := hb₂) hu ?_ ?_
    · rw [Phi_mk, Phi_mk]
      exact e.apply_symm_apply _
    · rw [Phi_snd, Phi_snd]
  have hfg : ∀ c, phiF hu e.toLinearMap hl0 (phiF hu e.symm.toLinearMap hl1 c) = c := by
    intro c
    have h := phiF_of hu e.toLinearMap hl0 he0 (Phi hu e.symm.toLinearMap hl1 (liftN α₂ c))
    rw [hinv2] at h
    exact h
  have hgf : ∀ c, phiF hu e.symm.toLinearMap hl1 (phiF hu e.toLinearMap hl0 c) = c := by
    intro c
    have h := phiF_of hu e.symm.toLinearMap hl1 he1 (Phi hu e.toLinearMap hl0 (liftN α₁ c))
    rw [hinv1] at h
    exact h
  have hp : Phi hu e.toLinearMap hl0 (bN α₁ β₁ u hb₁) = bN α₂ β₂ u hb₂ := by
    refine uniq_N (β₂ := β₂) (hb₂ := hb₂) hu ?_ ?_
    · rw [Phi_mk]
      have h1 : (Submodule.Quotient.mk (bN α₁ β₁ u hb₁) : CG α₁ β₁ u hb₁) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
      have h2 : (Submodule.Quotient.mk (bN α₂ β₂ u hb₂) : CG α₂ β₂ u hb₂) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
      rw [h1, h2, map_zero]
    · rw [Phi_snd] <;> rfl
  have hβ : phiF hu e.toLinearMap hl0 β₁ = β₂ := by
    have h := phiF_of hu e.toLinearMap hl0 he0 (bN α₁ β₁ u hb₁)
    rw [hp] at h
    exact h
  have hα : ∀ c, α₂ (phiF hu e.toLinearMap hl0 c) = α₁ c := by
    intro c
    have h1 := (mem_NF α₁).1 (liftN α₁ c).2
    have h2 := (mem_NF α₂).1 (Phi hu e.toLinearMap hl0 (liftN α₁ c)).2
    rw [Phi_snd] at h2
    exact add_right_cancel (h2.trans h1.symm)
  refine ⟨⟨LinearEquiv.ofLinear (phiL hu e.toLinearMap hl0 he0)
      (phiL hu e.symm.toLinearMap hl1 he1)
      (LinearMap.ext fun c => hfg c) (LinearMap.ext fun c => hgf c), hβ, fun c => hα c⟩, ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    refine (Fψ_mk hu hb₁ hb₂ _ x).trans
      ((congrArg Submodule.Quotient.mk ?_).trans (Phi_mk hu e.toLinearMap hl0 x))
    apply Subtype.ext
    rw [PhiN_apply]
    refine Prod.ext ?_ ?_
    · exact phiF_of hu e.toLinearMap hl0 he0 x
    · exact (Phi_snd hu e.toLinearMap hl0 x).symm
end Formalism.L2.SG.Pf.PCount.BI
