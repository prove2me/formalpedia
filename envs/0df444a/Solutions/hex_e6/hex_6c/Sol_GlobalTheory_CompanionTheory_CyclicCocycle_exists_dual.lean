-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:20:22.270629+00:00
-- url     : https://prove2.me/submissions/54add63f-962b-4b84-b1f4-1f9b9f1d4ae9

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution {k E : Type*} [Field k] [Field E] [Algebra k E] {ℓ : ℕ} (σ : E ≃ₐ[k] E)
    (hinj : Set.InjOn (fun i : ℕ => σ ^ i) (Set.Iio ℓ)) (b : Module.Basis (Fin ℓ) k E) :
    ∃ a : Fin ℓ → E, ∀ i : Fin ℓ,
      ∑ j, a j * (σ ^ (i : ℕ)) (b j) = if (i : ℕ) = 0 then 1 else 0 := by
  classical
  let M : Matrix (Fin ℓ) (Fin ℓ) E := Matrix.of fun i j => (σ ^ (i : ℕ)) (b j)
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hvj : ∀ j, ∑ i, v i * (σ ^ (i : ℕ)) (b j) = 0 := by
      intro j
      have := congrFun hv j
      simpa [Matrix.vecMul, dotProduct, M] using this
    have hall : ∀ z : E, ∑ i, v i * (σ ^ (i : ℕ)) z = 0 := by
      intro z
      rw [← b.sum_repr z]
      simp only [map_sum, map_smul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := congrArg (fun w => b.repr z j • w) (hvj j)
      simp only [smul_zero, Finset.smul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm]
    let f : Fin ℓ → (E →* E) := fun i => ((σ ^ (i : ℕ) : E ≃ₐ[k] E) : E →* E)
    have hf : Function.Injective f := by
      intro i j hij
      have h1 : (σ ^ (i : ℕ) : E ≃ₐ[k] E) = σ ^ (j : ℕ) := by
        ext z
        exact DFunLike.congr_fun hij z
      exact Fin.ext (hinj i.2 j.2 h1)
    have li := (linearIndependent_monoidHom E E).comp f hf
    have hz := Fintype.linearIndependent_iff.mp li v (by
      funext z
      simpa [f] using hall z)
    exact hv0 (funext hz)
  let e : Fin ℓ → E := fun i => if (i : ℕ) = 0 then 1 else 0
  refine ⟨M⁻¹.mulVec e, fun i => ?_⟩
  have h1 : M.mulVec (M⁻¹.mulVec e) = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have h2 := congrFun h1 i
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h2
  simp only [e] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
end GlobalTheory.CompanionTheory.CyclicCocycle
