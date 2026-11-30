-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity.RelLen.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:36.9273+00:00
-- url     : https://prove2.me/submissions/c1924eac-94ff-4184-ad85-ea8124086f68

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Theorems.hex_e3.hex_aa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationKernelIdentity_v_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
variable {C : Type} [Field C]
variable {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
namespace RelLen
theorem _root_.solution (v : AddValuation C (WithTop ℝ)) {M : Type} [AddCommGroup M]
    [Module (Int0 v) M] {X' X : Submodule (Int0 v) M} {r r' : ℝ}
    (h : RelLen v X' X r) (h' : RelLen v X' X r') : r = r' := by
  obtain ⟨n, b, b', A, hA, hr⟩ := h
  obtain ⟨m, c, c', B, hB, hr'⟩ := h'
  have hnm : n = m := by simpa using Fintype.card_congr (b.indexEquiv c)
  subst hnm
  have hle : X' ≤ X := by
    intro x hx
    have : (x : M) = ∑ k, b'.repr ⟨x, hx⟩ k • (b' k : M) := by
      have := congrArg X'.subtype (b'.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      exact this.symm
    rw [this]
    refine X.sum_mem fun k _ => X.smul_mem _ ?_
    rw [hA k]
    exact X.sum_mem fun i _ => X.smul_mem _ (b i).2
  have key : ∀ (b : Basis (Fin n) (Int0 v) X) (b' : Basis (Fin n) (Int0 v) X')
      (A : Matrix (Fin n) (Fin n) (Int0 v)), (∀ k, (b' k : M) = ∑ i, A i k • (b i : M)) →
      LinearMap.toMatrix b' b (Submodule.inclusion hle) = A := by
    intro b b' A hA
    ext i k
    have : Submodule.inclusion hle (b' k) = ∑ i, A i k • b i := by
      apply Subtype.ext
      simpa using hA k
    rw [LinearMap.toMatrix_apply, this]
    simp [Finsupp.single_apply]
  have hAB : A = b.toMatrix c * B * c'.toMatrix b' := by
    rw [← key b b' A hA, ← key c c' B hB, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  have u1 : IsUnit (b.toMatrix c).det := by
    letI := b.invertibleToMatrix c
    exact Matrix.isUnit_det_of_invertible _
  have u2 : IsUnit (c'.toMatrix b').det := by
    letI := c'.invertibleToMatrix b'
    exact Matrix.isUnit_det_of_invertible _
  have : v (A.det : C) = v (B.det : C) := by
    rw [hAB, Matrix.det_mul, Matrix.det_mul, Subring.coe_mul, Subring.coe_mul, v.map_mul,
      v.map_mul, v_unit v u1, v_unit v u2, zero_add, add_zero]
  rw [hr, hr'] at this
  exact_mod_cast this
end RelLen
end GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
