-- Prove2me | solution 1 for GlobalTheory.semisimple_mem_sum_endo_images
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:55.757945+00:00
-- url     : https://prove2.me/submissions/79de37f1-e813-4018-b51c-ed023efa7f7d

import Mathlib
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleAnnihilatorSpanEndomorphisms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M]
    (hM : IsSemisimpleModule R M) (n : ℕ) (w : Fin n → M) (v : M)
    (h : ∀ a : R, (∀ j, a • w j = 0) → a • v = 0) :
    ∃ f : Fin n → (M →ₗ[R] M), v = ∑ j, f j (w j) := by
  have : IsSemisimpleModule R (Fin n → M) := inferInstance
  set A := LinearMap.toSpanSingleton R (Fin n → M) w with hA
  set B := LinearMap.toSpanSingleton R M v with hB
  have hk : LinearMap.ker A ≤ LinearMap.ker B := by
    intro a ha
    simp only [LinearMap.mem_ker, hA, hB, LinearMap.toSpanSingleton_apply] at ha ⊢
    apply h a
    intro j
    have := congrFun ha j
    simpa using this
  let φ : LinearMap.range A →ₗ[R] M :=
    (Submodule.liftQ _ B hk) ∘ₗ (LinearMap.quotKerEquivRange A).symm.toLinearMap
  obtain ⟨F, hF⟩ := IsSemisimpleModule.extension_property (LinearMap.range A).subtype
    (Submodule.injective_subtype _) φ
  refine ⟨fun j => F ∘ₗ LinearMap.single R (fun _ => M) j, ?_⟩
  have hw : w ∈ LinearMap.range A := ⟨1, by simp [hA]⟩
  have h1 : F w = v := by
    have := LinearMap.congr_fun hF ⟨w, hw⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this]
    have e : (LinearMap.quotKerEquivRange A).symm ⟨w, hw⟩ = Submodule.Quotient.mk 1 := by
      rw [LinearEquiv.symm_apply_eq]
      ext1
      simp [hA]
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Submodule.liftQ_apply, hB,
      LinearMap.toSpanSingleton_apply, one_smul]
  rw [← h1]
  conv_lhs => rw [← Finset.univ_sum_single w]
  simp [map_sum]
end GlobalTheory
