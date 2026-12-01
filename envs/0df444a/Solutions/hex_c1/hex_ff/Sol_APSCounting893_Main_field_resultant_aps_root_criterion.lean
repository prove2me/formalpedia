-- Prove2me | solution 1 for APSCounting893.Main.field_resultant_aps_root_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:33:00.792905+00:00
-- url     : https://prove2.me/submissions/46ec739a-63bd-4071-ab99-23ee70d03b27

import Theorems.hex_5b.hex_49.Thm_APSCounting893_Main_actual_zero_fiber_resultant_product
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma field_normalization_zero {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) : FieldGeometry.normalization c 0 = 0 := by
  funext i
  simp [FieldGeometry.normalization, FieldGeometry.normalizationPolynomials, evaluate]

lemma field_aps_iff_separating_product_zero {K : Type} [Field K]
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K)
    (hsep : Set.InjOn (fun y : Affine K (F.n+1) => ∑ j, lam j * y j)
      (FieldGeometry.zeroFiber F D.c ∪ {0}))
    (S : Finset (Affine K (F.n+1))) (hS : (S : Set _) = FieldGeometry.zeroFiber F D.c)
    (c : K) (hc : c ≠ 0) (M : Affine K (F.n+1) → ℕ) (hM : ∀ y ∈ S, 0 < M y) :
    (0 : Affine K (F.n+1)) ∈ imageClosure F.F ↔
      (Polynomial.C c * ∏ y ∈ S,
        (Polynomial.X - Polynomial.C (∑ j, lam j * y j)) ^ M y).eval 0 = 0 := by
  classical
  let ell : Affine K (F.n+1) → K := fun y => ∑ j, lam j * y j
  have hell0 : ell 0 = 0 := by simp [ell]
  have hzero : (0 : Affine K (F.n+1)) ∈ FieldGeometry.zeroFiber F D.c ↔
      (0 : Affine K (F.n+1)) ∈ imageClosure F.F := by
    simp only [FieldGeometry.zeroFiber, Set.mem_setOf_eq, field_normalization_zero, and_true]
  have hEval : (Polynomial.C c * ∏ y ∈ S,
      (Polynomial.X - Polynomial.C (ell y)) ^ M y).eval 0 =
      c * ∏ y ∈ S, (-ell y) ^ M y := by
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    exact map_prod (Polynomial.evalRingHom 0) _ S |>.trans (by simp)
  change _ ↔ (Polynomial.C c * ∏ y ∈ S,
      (Polynomial.X - Polynomial.C (ell y)) ^ M y).eval 0 = 0
  rw [hEval]
  constructor
  · intro h
    have h0S : (0 : Affine K (F.n+1)) ∈ S := by
      change (0 : Affine K (F.n+1)) ∈ (S : Set _)
      rw [hS]
      exact hzero.mpr h
    have hz := Finset.prod_eq_zero_iff.mpr
      (show ∃ y ∈ S, (-ell y) ^ M y = 0 from
        ⟨0, h0S, by rw [hell0, neg_zero, zero_pow (hM 0 h0S).ne']⟩)
    rw [hz, mul_zero]
  · intro h
    have hp : (∏ y ∈ S, (-ell y) ^ M y) = 0 := (mul_eq_zero.mp h).resolve_left hc
    obtain ⟨y, hy, hpow⟩ := Finset.prod_eq_zero_iff.mp hp
    have hyzero : ell y = 0 := by
      by_contra hn
      exact pow_ne_zero (M y) (neg_ne_zero.mpr hn) hpow
    have hyfiber : y ∈ FieldGeometry.zeroFiber F D.c := by
      rw [← hS]
      exact hy
    have hyeq : y = 0 := hsep (Set.mem_union_left _ hyfiber)
      (Set.mem_union_right _ (Set.mem_singleton 0)) (hyzero.trans hell0.symm)
    apply hzero.mp
    rwa [← hyeq]

lemma field_resultant_aps_root_criterion_proof
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K)
    (hsep : Set.InjOn (fun y : Affine K (F.n+1) => ∑ j, lam j * y j)
      (FieldGeometry.zeroFiber F D.c ∪ {0}))
    (d : Fin (F.n+(F.n+1)) → ℕ) (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha
      (Fin.cast (Nat.add_comm F.n (F.n+1)) i)).totalDegree ≤ d i) :
    (0 : Affine K (F.n+1)) ∈ imageClosure F.F ↔
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)
        (nestedTrailing [0,1,2] (auxiliaryResultant F.F D.c D.alpha lam d))).eval 0 = 0 := by
  obtain ⟨S, M, c, hS, hc, hM, hProduct⟩ :=
    actual_zero_fiber_resultant_product K F D lam d hd hDegree
  rw [hProduct]
  exact field_aps_iff_separating_product_zero F D lam hsep S hS c hc M hM
end APSCounting893.Main
end Component_0

open APSCounting893.Main
open MvPolynomial
theorem solution
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K)
    (hsep : Set.InjOn (fun y : Affine K (F.n+1) => ∑ j, lam j * y j)
      (FieldGeometry.zeroFiber F D.c ∪ {0}))
    (d : Fin (F.n+(F.n+1)) → ℕ) (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha
      (Fin.cast (Nat.add_comm F.n (F.n+1)) i)).totalDegree ≤ d i) :
    (0 : Affine K (F.n+1)) ∈ imageClosure F.F ↔
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 4 => if i = 3 then Polynomial.X else 0)
        (nestedTrailing [0,1,2] (auxiliaryResultant F.F D.c D.alpha lam d))).eval 0 = 0 := by
  exact field_resultant_aps_root_criterion_proof K F D lam hsep d hd hDegree

