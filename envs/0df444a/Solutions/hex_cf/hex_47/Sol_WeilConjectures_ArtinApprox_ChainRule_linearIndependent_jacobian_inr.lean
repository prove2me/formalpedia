-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.ChainRule.linearIndependent_jacobian_inr
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:18.015236+00:00
-- url     : https://prove2.me/submissions/e2a2edd2-1c6f-4f0d-b16f-ca8322c36d34

import Mathlib
import Definitions.hex_0d.hex_20.Def_WeilConjectures_ArtinApprox_ChainRule

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.ChainRule.linearIndependent_jacobian_inr`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.ChainRule

open WeilConjectures.ArtinApprox.Jacobian

open MvPolynomial

section Rank

variable {K : Type*} [Field K] {σ τ : Type*} [Fintype σ] [Fintype τ]

attribute [local instance] isDomain_mvPowerSeries

/-- Linear independence of the $y$-part of the jacobian -/
theorem _root_.solution (ŷ : τ → MvPowerSeries σ K) {h : ℕ}
    (f : Fin h → MvPolynomial (σ ⊕ τ) K)
    (hf : ∀ i, aeval (Sum.elim MvPowerSeries.X ŷ) (f i) = 0) (e : Fin h → σ ⊕ τ)
    (he : aeval (Sum.elim MvPowerSeries.X ŷ) (Matrix.of fun i j ↦ pderiv (e j) (f i)).det ≠ 0) :
    LinearIndependent (FractionRing (MvPowerSeries σ K)) fun i k ↦
      algebraMap (MvPowerSeries σ K) (FractionRing (MvPowerSeries σ K))
        (aeval (Sum.elim MvPowerSeries.X ŷ) (pderiv (Sum.inr k) (f i))) := by
  classical
  set F := FractionRing (MvPowerSeries σ K)
  let φ : MvPolynomial (σ ⊕ τ) K →+* F :=
    (algebraMap (MvPowerSeries σ K) F).comp (aeval (Sum.elim MvPowerSeries.X ŷ)).toRingHom
  have hinj : Function.Injective (algebraMap (MvPowerSeries σ K) F) :=
    IsFractionRing.injective _ _
  have hφ : ∀ p, φ p = 0 ↔ aeval (Sum.elim MvPowerSeries.X ŷ) p = 0 := fun p ↦ by
    change algebraMap (MvPowerSeries σ K) F (aeval (Sum.elim MvPowerSeries.X ŷ) p) = 0 ↔ _
    rw [map_eq_zero_iff _ hinj]

  let J : Fin h → σ ⊕ τ → F := fun i v ↦ φ (pderiv v (f i))
  let Jy : Fin h → τ → F := fun i k ↦ J i (Sum.inr k)
  let Dm : τ → σ → F := fun k j ↦ algebraMap _ F (MvPowerSeries.pderiv K j (ŷ k))

  have hchain : ∀ i j, J i (Sum.inl j) = -∑ k, Jy i k * Dm k j := by
    intro i j
    have h0 := congrArg (algebraMap _ F) (congrArg (MvPowerSeries.pderiv K j) (hf i))
    rw [pderiv_aeval_sumElim, map_zero, map_zero, map_add, map_sum] at h0
    simp only [map_mul] at h0
    simp only [J, Jy, Dm, φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination h0

  let T : (τ → F) →ₗ[F] (σ ⊕ τ → F) :=
    { toFun := fun w ↦ Sum.elim (fun j ↦ -∑ k, w k * Dm k j) w
      map_add' := fun w w' ↦ by
        ext (j | k)
        · simp [add_mul, Finset.sum_add_distrib]; ring
        · simp
      map_smul' := fun c w ↦ by
        ext (j | k)
        · simp [mul_assoc]
          rw [mul_neg, Finset.mul_sum]
        · simp }
  have hJT : T ∘ Jy = J := by
    funext i v
    rcases v with j | k
    · exact (hchain i j).symm
    · rfl

  let N : Matrix (Fin h) (Fin h) F := Matrix.of fun i j ↦ J i (e j)
  have hN : N.det ≠ 0 := by
    have : N = φ.mapMatrix (Matrix.of fun i j ↦ pderiv (e j) (f i)) := by
      ext i j; rfl
    rw [this, ← RingHom.map_det, Ne, hφ]
    exact he
  have hJ : LinearIndependent F J := by
    let P : (σ ⊕ τ → F) →ₗ[F] (Fin h → F) := LinearMap.funLeft F F e
    apply LinearIndependent.of_comp P
    have : P ∘ J = fun i ↦ N i := by funext i; rfl
    rw [this]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hN
  apply LinearIndependent.of_comp T
  change LinearIndependent F (T ∘ Jy)
  rw [hJT]
  exact hJ

end Rank

end WeilConjectures.ArtinApprox.ChainRule
end

end
