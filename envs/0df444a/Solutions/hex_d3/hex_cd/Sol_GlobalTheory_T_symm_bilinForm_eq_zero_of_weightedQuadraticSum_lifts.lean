-- Prove2me | solution 1 for GlobalTheory.T.symm_bilinForm_eq_zero_of_weightedQuadraticSum_lifts
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:25:01.124152+00:00
-- url     : https://prove2.me/submissions/c80ae0f2-6549-4281-804c-08005747dd2a

import Mathlib
import Definitions.hex_b6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmBilinFormEqZeroOfWeightedQuadraticSumLifts
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_8e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmBilinFormEqZeroOfWeightedQuadraticSumLiftsStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem solution : ∀ (W : Matrix (Fin 8) (Fin 8) ℤ), PosW W → ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ r : ℕ, (∃ ε : Fin 8 → ℤ, Nat.Coprime N (2 * (∑ u, ∑ v, W u v * ε u * ε v).natAbs)) → ∀ μ : (Fin 8 → Fin r → ZMod N) → (Fin 8 → Fin r → ℤ), (∀ c u i, ((μ c u i : ℤ) : ZMod N) = c u i) → ∀ b : LinearMap.BilinForm ℤ (Fin r → ℤ), (∀ x y, b x y = b y x) → (∀ c, qW W b (μ c) = 0) → b = 0 := by
  intro W _ N _ hN r hε μ hμ b hsymm hq
  obtain ⟨ε, hcop⟩ := hε
  have hcop2 : Nat.Coprime N 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) hcop
  have hcops : Nat.Coprime N (∑ u, ∑ v, W u v * ε u * ε v).natAbs :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hcop
  have hunit : IsUnit ((Int.castRingHom (ZMod N)) (∑ u, ∑ v, W u v * ε u * ε v)) := by
    rw [eq_intCast]
    rcases Int.natAbs_eq (∑ u, ∑ v, W u v * ε u * ε v) with h | h
    · rw [h, Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime _ _).2 hcops.symm
    · rw [h, Int.cast_neg, Int.cast_natCast]
      exact ((ZMod.isUnit_iff_coprime _ _).2 hcops.symm).neg
  have hcopZ : IsCoprime (N : ℤ) 2 := by
    have := Nat.isCoprime_iff_coprime.2 hcop2
    exact_mod_cast this
  -- the mod-N step for a symmetric integer matrix
  have modN : ∀ A : Matrix (Fin r) (Fin r) ℤ, (∀ i j, A i j = A j i) →
      (∀ c, ∑ u, ∑ v, W u v * (μ c u ⬝ᵥ (Matrix.mulVec A (μ c v))) = 0) → ∀ i j, (N : ℤ) ∣ A i j := by
    intro A hA h
    have hdiag : ∀ x : Fin r → ℤ, (N : ℤ) ∣ x ⬝ᵥ (Matrix.mulVec A x) := by
      intro x
      have h2 : ∀ u v, (Int.castRingHom (ZMod N))
            (W u v * (μ (fun u i => ((ε u * x i : ℤ) : ZMod N)) u ⬝ᵥ
              (Matrix.mulVec A (μ (fun u i => ((ε u * x i : ℤ) : ZMod N)) v)))) =
          (Int.castRingHom (ZMod N)) (W u v * ε u * ε v) *
            (Int.castRingHom (ZMod N)) (x ⬝ᵥ (Matrix.mulVec A x)) := by
        intro u v
        simp only [dotProduct, Matrix.mulVec, map_mul, map_sum, eq_intCast, hμ, Int.cast_mul]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have h3 : (Int.castRingHom (ZMod N)) (∑ u, ∑ v, W u v * ε u * ε v) *
          (Int.castRingHom (ZMod N)) (x ⬝ᵥ (Matrix.mulVec A x)) = 0 := by
        rw [← map_zero (Int.castRingHom (ZMod N)), ← h (fun u i => ((ε u * x i : ℤ) : ZMod N))]
        simp only [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (h2 u v).symm
      have h4 := (hunit.mul_right_eq_zero).1 h3
      rw [eq_intCast] at h4
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
    intro i j
    have e1 : ∀ k l, (Pi.single k (1 : ℤ) : Fin r → ℤ) ⬝ᵥ (Matrix.mulVec A (Pi.single l 1)) = A k l := by
      intro k l
      rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
      rfl
    have hii := hdiag (Pi.single i 1)
    have hjj := hdiag (Pi.single j 1)
    have hij := hdiag (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, e1, e1, e1, e1] at hij
    rw [e1] at hii hjj
    rw [hA j i] at hij
    have h2' : (N : ℤ) ∣ 2 * A i j := by
      have := dvd_sub (dvd_sub hij hii) hjj
      have e : A i i + A i j + (A i j + A j j) - A i i - A j j = 2 * A i j := by ring
      rwa [e] at this
    exact hcopZ.dvd_of_dvd_mul_left h2'
  -- the Gram matrix of b
  have hbB : ∀ y z, b y z = y ⬝ᵥ (Matrix.mulVec (LinearMap.BilinForm.toMatrix' b) z) := by
    intro y z
    rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  have hBsymm : ∀ i j, LinearMap.BilinForm.toMatrix' b i j = LinearMap.BilinForm.toMatrix' b j i := by
    intro i j
    rw [LinearMap.BilinForm.toMatrix'_apply, LinearMap.BilinForm.toMatrix'_apply, hsymm]
  have hqB : ∀ c, ∑ u, ∑ v, W u v *
      (μ c u ⬝ᵥ (Matrix.mulVec (LinearMap.BilinForm.toMatrix' b) (μ c v))) = 0 := by
    intro c
    have h0 := hq c
    unfold GlobalTheory.Poinc.qW at h0
    simpa only [hbB] using h0
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hpow : ∀ k : ℕ, ∀ i j, ((N : ℤ) ^ k) ∣ LinearMap.BilinForm.toMatrix' b i j := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      obtain ⟨A, hBA⟩ : ∃ A : Matrix (Fin r) (Fin r) ℤ,
          LinearMap.BilinForm.toMatrix' b = ((N : ℤ) ^ k) • A := by
        refine ⟨Matrix.of fun i j => LinearMap.BilinForm.toMatrix' b i j / (N : ℤ) ^ k, ?_⟩
        ext i j
        rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (ih i j)).symm
      have hNk : ((N : ℤ) ^ k) ≠ 0 := pow_ne_zero _ hNz
      have hAs : ∀ i j, A i j = A j i := by
        intro i j
        have := hBsymm i j
        rw [hBA, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at this
        exact mul_left_cancel₀ hNk this
      have hqA : ∀ c, ∑ u, ∑ v, W u v * (μ c u ⬝ᵥ (Matrix.mulVec A (μ c v))) = 0 := by
        intro c
        have h0 := hqB c
        rw [hBA] at h0
        have h5 : ((N : ℤ) ^ k) * ∑ u, ∑ v, W u v * (μ c u ⬝ᵥ (Matrix.mulVec A (μ c v))) = 0 := by
          rw [← h0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          ring
        exact (mul_eq_zero.1 h5).resolve_left hNk
      intro i j
      obtain ⟨d, hd⟩ := modN A hAs hqA i j
      rw [hBA, Matrix.smul_apply, smul_eq_mul, hd, pow_succ]
      exact ⟨d, by ring⟩
  have hB0 : LinearMap.BilinForm.toMatrix' b = 0 := by
    ext i j
    have h := hpow (LinearMap.BilinForm.toMatrix' b i j).natAbs i j
    rw [Matrix.zero_apply]
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.lt_pow_self (by omega)
  rw [← Matrix.toBilin'_toMatrix' b, hB0, map_zero]
