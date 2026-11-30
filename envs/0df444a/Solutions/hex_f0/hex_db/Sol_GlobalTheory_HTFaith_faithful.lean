-- Prove2me | solution 1 for GlobalTheory.HTFaith.faithful
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:40:59.246174+00:00
-- url     : https://prove2.me/submissions/8c790467-6698-421d-a800-f0ad5f1c020d

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Theorems.hex_d0.hex_68.Thm_GlobalTheory_HTFaith_approx
import Theorems.hex_d0.hex_f9.Thm_GlobalTheory_HTFaith_kernel
import Theorems.hex_42.hex_71.Thm_GlobalTheory_HTFaith_saturate
import Theorems.hex_70.hex_58.Thm_GlobalTheory_HTFaith_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct
namespace GlobalTheory.HTFaith
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (x : D.O), (∀ y : D.La, x • y = 0) → x = 0 := by
  intro p _ D x hx
  classical
  haveI := D.freeO; haveI := D.finO; haveI := D.freeLa; haveI := D.finLa
  by_contra hne
  obtain ⟨k, x', rfl, hx'⟩ := GlobalTheory.HTFaith.saturate p D.O x hne
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hx'0 : ∀ y : D.La, x' • y = 0 := by
    intro y
    have := hx y
    rw [smul_assoc] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ hp0)
  obtain ⟨φ⟩ := D.splitP
  let J : Ideal (𝓞 D.F ⊗[ℤ] ℤ_[p]) := Ideal.span {((p : ℤ) : 𝓞 D.F ⊗[ℤ] ℤ_[p])}
  let π : (𝓞 D.F ⊗[ℤ] ℤ_[p]) →+* (𝓞 D.F ⊗[ℤ] ℤ_[p]) ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ r, π ((p : ℤ) • r) = 0 := by
    intro r
    rw [zsmul_eq_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  let Φ : D.O →+* Matrix (Fin D.m) (Fin D.m) ((𝓞 D.F ⊗[ℤ] ℤ_[p]) ⧸ J) :=
    π.mapMatrix.comp (φ.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)
  have hΦ : ∀ a, Φ a = (φ (a ⊗ₜ 1)).map π := fun a => rfl
  have hker : ∀ a : D.O, Φ a = 0 → ∃ u, a = (p : ℤ) • u := by
    intro a ha
    have hr : ∀ i j, ∃ r, φ (a ⊗ₜ 1) i j = (p : ℤ) • r := by
      intro i j
      have h1 := congrFun (congrFun ha i) j
      rw [hΦ, Matrix.map_apply, Matrix.zero_apply] at h1
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
      exact ⟨r, by rw [← hr, zsmul_eq_mul, mul_comm]⟩
    choose r hr using hr
    apply GlobalTheory.HTFaith.kernel p D.O a (φ.symm (Matrix.of r))
    rw [← map_zsmul φ.symm, ← φ.symm_apply_apply (a ⊗ₜ 1)]
    congr 1
    ext i j
    rw [hr, Matrix.smul_apply, Matrix.of_apply]
  have hsurj : ∀ A : Matrix (Fin D.m) (Fin D.m) ((𝓞 D.F ⊗[ℤ] ℤ_[p]) ⧸ J), ∃ a, Φ a = A := by
    intro A
    choose B hB using fun i j => Ideal.Quotient.mk_surjective (I := J) (A i j)
    obtain ⟨a, z, hz⟩ := GlobalTheory.HTFaith.approx p D.O (φ.symm (Matrix.of B))
    refine ⟨a, ?_⟩
    have h1 : φ (a ⊗ₜ 1) = Matrix.of B - (p : ℤ) • φ z := by
      rw [← map_zsmul, ← φ.apply_symm_apply (Matrix.of B), hz, map_add]; abel
    ext i j
    rw [hΦ, h1, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, map_sub, hπ, sub_zero, Matrix.of_apply]
    exact hB i j
  have hsurjF : ∀ r : (𝓞 D.F ⊗[ℤ] ℤ_[p]) ⧸ J, ∃ c : 𝓞 D.F, π (c ⊗ₜ 1) = r := by
    intro r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨c, z, hz⟩ := GlobalTheory.HTFaith.approx p (𝓞 D.F) s
    exact ⟨c, by rw [hz, map_add, hπ, add_zero]⟩
  have hscal : ∀ c : 𝓞 D.F, Φ (algebraMap _ _ c) = Matrix.scalar _ (π (c ⊗ₜ 1)) := by
    intro c
    rw [hΦ]
    have h1 : φ (algebraMap (𝓞 D.F) D.O c ⊗ₜ 1) = Matrix.scalar _ (c ⊗ₜ (1 : ℤ_[p])) := φ.commutes c
    rw [h1]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]
  have hne' : Φ x' ≠ 0 := fun h => hx' (hker x' h)
  obtain ⟨i, j, hij⟩ : ∃ i j, Φ x' i j ≠ 0 := by
    by_contra h; push_neg at h; exact hne' (Matrix.ext h)
  choose E hE using fun k l => hsurj (Matrix.single k l 1)
  let y := ∑ k, E k i * x' * E j k
  have hy : Φ y = Matrix.scalar _ (Φ x' i j) := by
    simp only [y, map_sum, map_mul, hE, Matrix.single_mul_mul_single, _root_.one_mul, _root_.mul_one]
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a (fun k _ hk => by simp [Matrix.single_apply, hk]) (by simp)]
      simp [Matrix.single_apply]
    · rw [Finset.sum_eq_zero (fun k _ => by simp [Matrix.single_apply]; intro h1 h2; exact absurd (h1.symm.trans h2) hab)]
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, hab]
  obtain ⟨c, hc⟩ := hsurjF (Φ x' i j)
  have h0 : Φ (y - algebraMap _ _ c) = 0 := by rw [map_sub, hy, hscal, hc, sub_self]
  obtain ⟨u, hu⟩ := hker _ h0
  have hyk : ∀ v : D.La, y • v = 0 := by
    intro v
    simp only [y, Finset.sum_smul, mul_smul, hx'0, smul_zero, Finset.sum_const_zero]
  have hc' : ∀ v : D.La, ∃ w, algebraMap (𝓞 D.F) D.O c • v = (p : ℤ) • w := by
    intro v
    refine ⟨-(u • v), ?_⟩
    have : algebraMap (𝓞 D.F) D.O c = y - (p : ℤ) • u := by rw [← hu]; abel
    rw [this, sub_smul, hyk, smul_assoc, zero_sub, smul_neg]
  obtain ⟨c', rfl⟩ := GlobalTheory.HTFaith.integral p D c hc'
  apply hij
  rw [← hc, ← TensorProduct.smul_tmul', hπ]
end GlobalTheory.HTFaith
