-- Prove2me | solution 1 for GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:42.672918+00:00
-- url     : https://prove2.me/submissions/75a85ad5-f2c0-4a5f-a2ae-776b1ddbdc79

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Theorems.hex_df.hex_d7.Thm_GlobalTheory_FiniteLengthCommutant_scalar_of_irred

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
variable {R : Type} [Ring R] [Algebra ℂ R]
namespace GlobalTheory.FiniteLengthCommutant
theorem _root_.solution (M N : Type) [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N] [IsSimpleModule R M] [IsSimpleModule R N]
    (hM : Module.rank ℂ M ≤ Cardinal.aleph0) : FiniteDimensional ℂ (M →ₗ[R] N) := by
  by_cases h : ∀ f : M →ₗ[R] N, f = 0
  · haveI : Subsingleton (M →ₗ[R] N) := ⟨fun a b => (h a).trans (h b).symm⟩
    infer_instance
  push_neg at h
  obtain ⟨f, hf⟩ := h
  let e : M ≃ₗ[R] N := LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)
  have htop : Submodule.span ℂ {f} = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let T : M →ₗ[R] M := e.symm.toLinearMap ∘ₗ g
    have hT : ∀ c : ℂ, (T.restrictScalars ℂ - c • 1 : Module.End ℂ M) =
        (T - c • LinearMap.id : M →ₗ[R] M).restrictScalars ℂ := fun c => by
      ext x; simp
    obtain ⟨c, hc⟩ := scalar_of_irred (fun P : Submodule ℂ M => ∃ Q : Submodule R M, P = Q.restrictScalars ℂ) hM
      (by
        rintro _ ⟨Q, rfl⟩
        rcases eq_bot_or_eq_top Q with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl)
      (T.restrictScalars ℂ)
      (fun c => ⟨LinearMap.ker (T - c • LinearMap.id : M →ₗ[R] M), by rw [hT]; rfl⟩)
      (fun c => ⟨LinearMap.range (T - c • LinearMap.id : M →ₗ[R] M), by rw [hT]; rfl⟩)
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    ext x
    have h1 : e.symm (g x) = c • x := congrArg (fun u : Module.End ℂ M => u x) hc
    have h2 : g x = f (c • x) := by
      rw [← h1]; exact (e.apply_symm_apply _).symm
    rw [h2, LinearMap.smul_apply, LinearMap.map_smul_of_tower]
  exact ⟨⟨{f}, by simpa using htop⟩⟩
end GlobalTheory.FiniteLengthCommutant
