-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.exists_res_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:07.861971+00:00
-- url     : https://prove2.me/submissions/62c12c84-0671-45a4-980d-fc42c0889d84

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
import Theorems.hex_7a.hex_30.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_exists_det_ne_zero
import Theorems.hex_e6.hex_6c.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_exists_dual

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
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution [FiniteDimensional k E] [IsGalois k E] [Infinite k]
    (σ : E ≃ₐ[k] E) (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) (u : GL (Fin n) E) :
    ∃ s : E, (res σ (Module.finrank k E) u s).det ≠ 0 := by
  classical
  have hord : orderOf σ = Module.finrank k E := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, IsGalois.card_aut_eq_finrank]
  have hinj : Set.InjOn (fun i : ℕ => σ ^ i) (Set.Iio (Module.finrank k E)) := by
    rw [← hord]
    exact pow_injOn_Iio_orderOf
  have hpos : 0 < Module.finrank k E := Module.finrank_pos
  let b := Module.finBasis k E
  obtain ⟨a, ha⟩ := exists_dual σ hinj b
  let y : Fin (Module.finrank k E) → Matrix (Fin n) (Fin n) E :=
    fun j => res σ (Module.finrank k E) u (b j)
  have hone : ∑ j, a j • y j = 1 := by
    have h1 : ∀ j, a j • y j = ∑ i : Fin (Module.finrank k E),
        (a j * (σ ^ (i : ℕ)) (b j)) • cMat σ u i := by
      intro j
      simp only [y, res]
      rw [Finset.sum_range, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ha]
    rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin (Module.finrank k E))]
    · simp [cMat]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · simp
  obtain ⟨t, ht⟩ := exists_det_ne_zero (k := k) y a (by rw [hone]; simp)
  refine ⟨∑ j, t j • b j, ?_⟩
  have : res σ (Module.finrank k E) u (∑ j, t j • b j) = ∑ j, algebraMap k E (t j) • y j := by
    simp only [y, res, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_smul, Algebra.smul_def (t j)]
  rwa [this]
end GlobalTheory.CompanionTheory.CyclicCocycle
