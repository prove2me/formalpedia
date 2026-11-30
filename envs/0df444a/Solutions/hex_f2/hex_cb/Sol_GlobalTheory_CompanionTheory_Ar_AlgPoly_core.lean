-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AlgPoly.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:15:06.039633+00:00
-- url     : https://prove2.me/submissions/8dc660b3-f97d-4d64-99ea-72fcef02d76d

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Theorems.hex_be.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_zero
import Theorems.hex_e9.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_mul
import Theorems.hex_a4.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_add
import Theorems.hex_49.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_sub
import Theorems.hex_72.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_sum
import Theorems.hex_e6.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_natCast_mul
import Theorems.hex_67.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_mem_of_aeval_eq_zero
import Theorems.hex_57.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_notMem_of_aeval_ne_zero
import Theorems.hex_36.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_common_denominator
import Theorems.hex_6a.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_lift_poly
import Theorems.hex_97.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_sum_derivative
import Theorems.hex_0e.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_sum_eval
import Theorems.hex_d0.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_evalAt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.AlgPoly
theorem _root_.solution {Ω' : Type} [Field Ω'] {y : (Σ k, ι k) → Ω} (hy : Birational y) (i : Ω →+* Ω') (α : Ω')
    (m : Polynomial Ω) (hsep : IsCoprime m (Polynomial.derivative m)) (hroot : Polynomial.eval₂ i α m = 0) :
    ∃ (n : ℕ) (c : ℕ → MRing ι) (a : K → ℕ) (G : MRing ι) (b : K → ℕ),
      (∀ j, IsMultiHomog (c j) a) ∧ IsMultiHomog G b ∧ G ∉ mCoordIdeal y ∧
      (∑ j ∈ Finset.range (n + 1), i (aeval y (c j)) * α ^ j = 0) ∧
      ∀ w ∈ mcPts (mCoordIdeal y), eval w (map (Int.castRingHom ℂ) G) ≠ 0 → ∀ τ : ℂ,
        ∑ j ∈ Finset.range (n + 1), eval w (map (Int.castRingHom ℂ) (c j)) * τ ^ j = 0 →
        ∑ j ∈ Finset.range (n + 1), (j : ℂ) * eval w (map (Int.castRingHom ℂ) (c j)) * τ ^ (j - 1) ≠ 0 := by
  classical
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨b, H, hH, hH0, hg⟩ := common_denominator hy
    (m.support.image m.coeff ∪ u.support.image u.coeff ∪ v.support.image v.coeff)
  obtain ⟨M, hMh, hMm⟩ := lift_poly (y := y) (H := H) m (fun j hj => hg _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))))
  obtain ⟨U, hUh, hUm⟩ := lift_poly (y := y) (H := H) u (fun j hj => hg _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))))
  obtain ⟨V, hVh, hVm⟩ := lift_poly (y := y) (H := H) v (fun j hj => hg _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))
  have hDh : ∀ j, IsMultiHomog ((Polynomial.derivative M).coeff j) b := fun j => by
    rw [Polynomial.coeff_derivative]
    exact_mod_cast form_natCast_mul (hMh (j + 1)) (j + 1)
  have hEh : ∀ j, IsMultiHomog ((U * M + V * Polynomial.derivative M - Polynomial.C (H * H)).coeff j)
      (b + b) := by
    intro j
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
      Polynomial.coeff_C]
    refine form_sub (form_add (form_sum _ _ fun x _ => form_mul (hUh _) (hMh _))
      (form_sum _ _ fun x _ => form_mul (hVh _) (hDh _))) ?_
    split_ifs
    · exact form_mul hH hH
    · exact form_zero _
  have hEm : (U * M + V * Polynomial.derivative M - Polynomial.C (H * H)).map
      (aeval y : MRing ι →ₐ[ℤ] Ω).toRingHom = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, Polynomial.map_C, hUm, hVm, hMm, Polynomial.derivative_C_mul]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination (Polynomial.C (aeval y H) * Polynomial.C (aeval y H)) * huv
  have hEmem : ∀ j, (U * M + V * Polynomial.derivative M - Polynomial.C (H * H)).coeff j ∈
      mCoordIdeal y := by
    intro j
    refine mem_of_aeval_eq_zero (hEh j) ?_
    have h2 := congrArg (fun p => Polynomial.coeff p j) hEm
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h2
    exact h2
  refine ⟨M.natDegree, fun j => M.coeff j, b, H, b, hMh, hH, notMem_of_aeval_ne_zero hH hH0, ?_, ?_⟩
  · have hdeg : (M.map (aeval y : MRing ι →ₐ[ℤ] Ω).toRingHom).natDegree < M.natDegree + 1 :=
      Nat.lt_succ_of_le Polynomial.natDegree_map_le
    have h1 := Polynomial.eval₂_eq_sum_range' i hdeg α
    simp only [Polynomial.coeff_map] at h1
    rw [hMm, Polynomial.eval₂_mul, Polynomial.eval₂_C, hroot, mul_zero] at h1
    exact h1.symm
  · intro w hw hG τ hτ hder
    have key : ∀ j, eval w (map (Int.castRingHom ℂ)
        ((U * M + V * Polynomial.derivative M - Polynomial.C (H * H)).coeff j)) = 0 :=
      fun j => hw.2 _ (hEmem j)
    have hE0 : (U * M + V * Polynomial.derivative M - Polynomial.C (H * H)).map (evalAt w) = 0 := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, evalAt_apply]
      exact key j
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← Polynomial.derivative_map, Polynomial.map_C] at hE0
    have hMe : (M.map (evalAt w)).eval τ = 0 := by
      rw [← sum_eval (M.map (evalAt w)) M.natDegree Polynomial.natDegree_map_le τ]
      simpa only [Polynomial.coeff_map, evalAt_apply] using hτ
    have hDe : (Polynomial.derivative (M.map (evalAt w))).eval τ = 0 := by
      rw [← sum_derivative (M.map (evalAt w)) M.natDegree Polynomial.natDegree_map_le τ]
      simpa only [Polynomial.coeff_map, evalAt_apply] using hder
    have h3 := congrArg (Polynomial.eval τ) hE0
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hMe,
      hDe, mul_zero, add_zero, zero_sub, Polynomial.eval_zero, neg_eq_zero, map_mul] at h3
    have hGH : evalAt w H ≠ 0 := by
      rw [evalAt_apply]
      exact hG
    exact hGH (mul_self_eq_zero.1 h3)
end GlobalTheory.CompanionTheory.Ar.AlgPoly
