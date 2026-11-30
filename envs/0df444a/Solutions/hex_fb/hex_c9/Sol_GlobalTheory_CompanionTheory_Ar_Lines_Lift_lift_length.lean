-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.Lift.lift_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:45:37.483371+00:00
-- url     : https://prove2.me/submissions/a6a5ad45-46f6-4827-9c0b-1b539cf61d69

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_6a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinates
import Theorems.hex_6b.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Lift_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines GlobalTheory.CompanionTheory.Ar.Lines.Lift
open ComplexAt
noncomputable section
variable {L : Type} [Field L] [NumberField L] {K : Type} [Field K] [NumberField K] [Algebra L K]
  {E : Type} [AddCommGroup E] [Module (𝓞 L) E]
namespace GlobalTheory.CompanionTheory.Ar.Lines.Lift
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (B : HermitianBundle.{0} L) (F : Submodule (𝓞 L) B.carrier) (i : ℕ) (f : Fin i → F) (c : F →ₗ[𝓞 L] (Fin i → L)), (∀ x, ∃ (D : 𝓞 L) (a : Fin i → 𝓞 L), D ≠ 0 ∧ D • x = ∑ j, a j • f j ∧ ∀ j, (D : L) * c x j = a j) → ∀ (K : Type) [Field K] [NumberField K] [Algebra L K] (x : Fin i → K), x ∈ Submodule.span (𝓞 K) ((fun (w : Fin i → L) j => algebraMap L K (w j)) '' (LinearMap.range c : Submodule (𝓞 L) (Fin i → L))) → ∃ X : (B.baseChange K).carrier, ∀ τ : K →+* ℂ, ((B.baseChange K).metric.form τ).inner ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] X) ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] X) = star (fun j => τ (x j)) ⬝ᵥ (gramMat B (τ.comp (algebraMap L K)) (fun j => (f j : B.carrier)) *ᵥ fun j => τ (x j)) := by
  intro L _ _ B F i f c hc K _ _ _ x hx
  obtain ⟨X, hX⟩ := exists_lift F f c hc x hx
  refine ⟨X, fun τ => ?_⟩
  change inner ℂ (FibreSpace.equiv B.metric (τ.comp (algebraMap L K))
      (baseChangeCoord τ ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] X)))
    (FibreSpace.equiv B.metric (τ.comp (algebraMap L K))
      (baseChangeCoord τ ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] X))) = _
  rw [hX τ]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [starRingEnd_apply]
  have e : gramMat B (τ.comp (algebraMap L K)) (fun j => (f j : B.carrier)) a b =
      inner ℂ (FibreSpace.equiv B.metric (τ.comp (algebraMap L K))
          ((1 : ComplexAt (τ.comp (algebraMap L K))) ⊗ₜ[𝓞 L] (f a : B.carrier)))
        (FibreSpace.equiv B.metric (τ.comp (algebraMap L K))
          ((1 : ComplexAt (τ.comp (algebraMap L K))) ⊗ₜ[𝓞 L] (f b : B.carrier))) := rfl
  rw [e]
  ring
end GlobalTheory.CompanionTheory.Ar.Lines.Lift
