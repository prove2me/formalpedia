-- Prove2me | solution 1 for GlobalTheory.exists_integral_basis_fixed_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:57:55.916721+00:00
-- url     : https://prove2.me/submissions/eaa0a823-1695-49a2-aab3-6adff997b555

import Mathlib
import Definitions.hex_2f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution (F : Type) [Field F] (R : Subring F)
    (hR : IsPrincipalIdealRing R) (hd : ∀ x : F, ∃ d ∈ R, d ≠ 0 ∧ d * x ∈ R)
    (N : ℕ) (e : Matrix (Fin N) (Fin N) F) :
    ∃ (n : ℕ) (u : Matrix (Fin N) (Fin n) F) (l : Matrix (Fin n) (Fin N) F),
      (∀ i k, u i k ∈ R) ∧ (∀ k i, l k i ∈ R) ∧ e * u = u ∧ l * u = 1 ∧
      ∀ x : Fin N → F, e.mulVec x = x → (u * l).mulVec x = x := by
  classical
  let c : (Fin N → R) →ₗ[R] (Fin N → F) := (Algebra.linearMap R F).compLeft (Fin N)
  have hc : ∀ x i, c x i = (x i : F) := fun _ _ => rfl
  have hcs : ∀ (a : R) x, c (a • x) = (a : F) • c x := by
    intro a x; ext i; simp [hc]
  let M : Submodule R (Fin N → R) :=
    LinearMap.eqLocus (((Matrix.toLin' e).restrictScalars R) ∘ₗ c) c
  have hM : ∀ x, x ∈ M ↔ e.mulVec (c x) = c x := by
    intro x; simp [M, LinearMap.mem_eqLocus]
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm (Pi.basisFun R (Fin N)) M
  have ha : ∀ k, snf.a k ≠ 0 := by
    intro k h
    have := snf.snf k
    rw [h, zero_smul] at this
    exact snf.bN.ne_zero k (Subtype.ext this)
  have hmem : ∀ k, e.mulVec (c (snf.bM (snf.f k))) = c (snf.bM (snf.f k)) := by
    intro k
    have h1 := (hM _).1 (snf.bN k).2
    rw [snf.snf k, hcs, Matrix.mulVec_smul] at h1
    have : (snf.a k : F) ≠ 0 := fun h => ha k (Subtype.ext h)
    exact smul_right_injective _ this h1
  let u : Matrix (Fin N) (Fin n) F := fun i k => (snf.bM (snf.f k) i : F)
  let l : Matrix (Fin n) (Fin N) F := fun k j => (snf.bM.repr (Pi.single j 1) (snf.f k) : F)
  have hl : ∀ (x : Fin N → R) k, l.mulVec (c x) k = (snf.bM.repr x (snf.f k) : F) := by
    intro x k
    have hx : x = ∑ j, x j • (Pi.single j 1 : Fin N → R) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp [Matrix.mulVec, dotProduct, l, hc, mul_comm, Finset.sum_apply']
  refine ⟨n, u, l, fun i k => Subtype.property _, fun i k => Subtype.property _, ?_, ?_, ?_⟩
  · ext i k
    exact congrFun (hmem k) i
  · ext k k'
    have := hl (snf.bM (snf.f k')) k
    refine Eq.trans this ?_
    by_cases h : k = k'
    · subst h; simp
    · have : snf.f k' ≠ snf.f k := fun h' => h (snf.f.injective h').symm
      simp [h, Finsupp.single_apply, this]
  · have key : ∀ y : Fin N → R, y ∈ M → (u * l).mulVec (c y) = c y := by
      intro y hy
      rw [← Matrix.mulVec_mulVec]
      have h1 : y = ∑ k, snf.bM.repr y (snf.f k) • snf.bM (snf.f k) := by
        conv_lhs => rw [← snf.bM.sum_repr y]
        symm
        refine Finset.sum_of_injOn snf.f (snf.f.injective.injOn) (by simp) ?_ (by simp)
        intro j _ hj
        have : j ∉ Set.range snf.f := by simpa using hj
        have := snf.repr_eq_zero_of_notMem_range ⟨y, hy⟩ this
        simp at this
        simp [this]
      rw [show l.mulVec (c y) = _ from funext (hl y)]
      ext i
      conv_rhs => rw [h1]
      simp [Matrix.mulVec, dotProduct, hc, u, mul_comm, Finset.sum_apply]
    intro x hx
    choose d hdR hd0 hdx using hd
    let D : F := ∏ j, d (x j)
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hd0 _
    have hDx : ∀ j, D * x j ∈ R := by
      intro j
      have : D * x j = (∏ i ∈ Finset.univ.erase j, d (x i)) * (d (x j) * x j) := by
        simp only [D]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; ring
      rw [this]
      exact R.mul_mem (R.prod_mem fun i _ => hdR _) (hdx _)
    let y : Fin N → R := fun j => ⟨D * x j, hDx j⟩
    have hy : c y = D • x := by ext j; simp [hc, y]
    have := key y ((hM y).2 (by rw [hy, Matrix.mulVec_smul, hx]))
    rw [hy, Matrix.mulVec_smul] at this
    exact smul_right_injective _ hD this
end GlobalTheory
