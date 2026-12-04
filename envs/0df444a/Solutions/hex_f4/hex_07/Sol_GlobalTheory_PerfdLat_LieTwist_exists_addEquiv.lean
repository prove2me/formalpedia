-- Prove2me | solution 1 for GlobalTheory.PerfdLat.LieTwist.exists_addEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:29.371758+00:00
-- url     : https://prove2.me/submissions/cc16040c-7fc3-4f3c-9356-906804d55b4f

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector TensorProduct GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LieTwist
namespace GlobalTheory.PerfdLat.LieTwist
theorem _root_.solution {A R B M L Q : Type} [CommRing A] [CommRing R] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup L] [Module R L] [AddCommGroup Q] [Module R Q] [Module B Q] {θ ψ : A →+* R}
    (hθ : Function.Surjective θ) (hψ : Function.Surjective ψ) (s q : R →+* B) (hq : Function.Surjective q)
    (hs : ∀ a, s (θ a) = q (ψ a)) (hQ : ∀ (r : R) (x : Q), q r • x = r • x)
    (t : M →ₛₗ[θ] L) (ht : Function.Surjective t) (π : M →ₛₗ[ψ] Q) (hπ : Function.Surjective π)
    (lam : L →+ Q) (hl : ∀ m, lam (t m) = π m)
    (hk : ∀ m, π m = 0 → ∃ f, t f = 0 ∧ m - f ∈ RingHom.ker ψ • (⊤ : Submodule A M)) :
    ∃ e : (ModuleCat.extendScalars s).obj (ModuleCat.of R L) ≃+ Q,
      ∀ (r : R) (y : L), e (q r ⊗ₜ[R, s] y) = r • lam y := by
  letI : Module R B := Module.compHom B s
  have hsm : ∀ (a : A) (r : B) (m : M), (s (θ a) * r) ⊗ₜ[R] t m = r ⊗ₜ[R] t (a • m) := fun a r m => by
    rw [map_smulₛₗ]
    exact TensorProduct.smul_tmul (θ a) r (t m)
  let F : B ⊗[R] L →+ Q :=
    TensorProduct.liftAddHom ((smulAddHom B Q).flip.comp lam).flip fun b r y => by
      obtain ⟨a, rfl⟩ := hθ b
      obtain ⟨m, rfl⟩ := ht y
      change (s (θ a) * r) • lam (t m) = r • lam (θ a • t m)
      rw [← map_smulₛₗ t, hl, hl, map_smulₛₗ π, hs, mul_comm, mul_smul, hQ]
  have hF : ∀ (r : R) (y : L), F (q r ⊗ₜ[R] y) = r • lam y := fun r y => hQ r (lam y)
  have hz : ∀ z : B ⊗[R] L, ∃ m, z = (1 : B) ⊗ₜ[R] t m := fun z => by
    induction z with
    | zero => exact ⟨0, by rw [map_zero, tmul_zero]⟩
    | tmul r y =>
      obtain ⟨r, rfl⟩ := hq r
      obtain ⟨a, rfl⟩ := hψ r
      obtain ⟨m, rfl⟩ := ht y
      exact ⟨a • m, by rw [← hsm, mul_one, hs]⟩
    | add x y hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', rfl⟩ := hy
      exact ⟨m + m', by rw [map_add, tmul_add]⟩
  have h1 : ∀ m, F ((1 : B) ⊗ₜ[R] t m) = π m := fun m => by rw [← map_one q, hF, one_smul, hl]
  refine ⟨AddEquiv.ofBijective F ⟨(injective_iff_map_eq_zero _).2 fun z h => ?_, fun x => ?_⟩, hF⟩
  · obtain ⟨m, rfl⟩ := hz z
    obtain ⟨f, hf, hm⟩ := hk m ((h1 m).symm.trans h)
    rw [← sub_zero (t m), ← hf, ← map_sub]
    refine Submodule.smul_induction_on (p := fun x => (1 : B) ⊗ₜ[R] t x = 0) hm (fun a ha m _ => ?_)
      fun x y hx hy => ?_
    · rw [← hsm, hs, show ψ a = 0 from ha, map_zero, zero_mul, zero_tmul]
    · rw [map_add, tmul_add, hx, hy, add_zero]
  · obtain ⟨m, rfl⟩ := hπ x
    exact ⟨_, h1 m⟩
end GlobalTheory.PerfdLat.LieTwist
