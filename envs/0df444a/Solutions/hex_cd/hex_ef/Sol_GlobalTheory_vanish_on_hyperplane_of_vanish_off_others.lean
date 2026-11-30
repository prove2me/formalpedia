-- Prove2me | solution 1 for GlobalTheory.vanish_on_hyperplane_of_vanish_off_others
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:36:52.434247+00:00
-- url     : https://prove2.me/submissions/fc472efc-1d50-468b-9f90-f9983636630a

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_e2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {k : ℕ} (b : A0 k) (L : Finset (A0 k)) (N : A0 k → ℂ), Continuous N → (∀ b' ∈ L, ∀ r : ℝ, b' ≠ r • b) →
  (∀ x, ⟪x, b⟫_ℝ = 0 → (∀ b' ∈ L, ⟪x, b'⟫_ℝ ≠ 0) → N x = 0) → ∀ x, ⟪x, b⟫_ℝ = 0 → N x = 0 := by
  intro k b L N hN hL hvan x hx
  set K : Submodule ℝ (A0 k) := (ℝ ∙ b)ᗮ with hK
  have memK : ∀ y : A0 k, y ∈ K ↔ ⟪y, b⟫_ℝ = 0 := fun y => by
    rw [hK, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
  have hopen : ∀ b' ∈ (L : Set (A0 k)), IsOpen {y : K | ⟪(y : A0 k), b'⟫_ℝ ≠ 0} := fun b' _ =>
    isOpen_ne_fun (by fun_prop) continuous_const
  have hdense : ∀ b' ∈ (L : Set (A0 k)), Dense {y : K | ⟪(y : A0 k), b'⟫_ℝ ≠ 0} := by
    intro b' hb'
    let P : Submodule ℝ K := LinearMap.ker ((innerₛₗ ℝ b').comp K.subtype)
    have hset : {y : K | ⟪(y : A0 k), b'⟫_ℝ ≠ 0} = (P : Set K)ᶜ := by
      ext y; simp [P, real_inner_comm]
    rw [hset, ← interior_eq_empty_iff_dense_compl]
    by_contra hne
    have htop := Submodule.eq_top_of_nonempty_interior' P (Set.nonempty_iff_ne_empty.2 hne)
    have hb'K : b' ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have : (⟨y, hy⟩ : K) ∈ P := htop ▸ Submodule.mem_top
      have h' : ⟪b', y⟫_ℝ = 0 := by simpa [P] using this
      rwa [real_inner_comm] at h'
    rw [hK, Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hb'K
    obtain ⟨r, hr⟩ := hb'K
    exact hL b' hb' r hr.symm
  have hD : Dense (⋂ b' ∈ (L : Set (A0 k)), {y : K | ⟪(y : A0 k), b'⟫_ℝ ≠ 0}) :=
    dense_biInter_of_isOpen hopen L.countable_toSet hdense
  have heq := Continuous.ext_on hD (hN.comp continuous_subtype_val) continuous_const (by
    intro y hy
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at hy
    exact hvan y ((memK y).1 y.2) hy)
  exact congrFun heq ⟨x, (memK x).2 hx⟩
end GlobalTheory
