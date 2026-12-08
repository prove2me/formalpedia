-- Prove2me | solution 1 for QTimeLock.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:10:35.142685+00:00
-- url     : https://prove2.me/submissions/ddb4f2d1-d4c1-46e7-a321-def1eb96126a

import Mathlib
import Definitions.hex_98.hex_e8.Def_QTimeLock_Experiments

set_option autoImplicit false

namespace Sol
open QTimeLock
open scoped Matrix ComplexOrder MatrixOrder

lemma bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {P : Type}
    [DecidableEq P] (L : Finset P) (ψ : P → E) (hψ : ∀ p ∈ L, ‖ψ p‖ = 1) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ p ∈ L, ∀ p' ∈ L, p ≠ p' → ‖inner ℂ (ψ p) (ψ p')‖ ≤ ε) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : L.card ≤ m) (x : E) :
    ∑ p ∈ L, ‖inner ℂ (ψ p) x‖ ^ 2 ≤ (1 + ((m : ℝ) - 1) * ε) * ‖x‖ ^ 2 := by
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hcr : (L.card : ℝ) ≤ m := by exact_mod_cast hm
  have hK : 0 ≤ 1 + ((m : ℝ) - 1) * ε := by
    have := mul_nonneg (sub_nonneg.2 hm1r) hε0
    linarith
  set y : E := ∑ p ∈ L, inner ℂ (ψ p) x • ψ p with hy
  set a : P → ℝ := fun i => ‖inner ℂ (ψ i) x‖ with ha
  set S : ℝ := ∑ i ∈ L, a i ^ 2 with hS
  have ha0 : ∀ i, 0 ≤ a i := fun i => norm_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have h1 : S ≤ ‖x‖ * ‖y‖ := by
    have e : inner ℂ x y = ((S : ℝ) : ℂ) := by
      rw [hy, inner_sum, hS]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right, ← inner_conj_symm x (ψ i), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have := norm_inner_le_norm (𝕜 := ℂ) x y
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0] at this
    exact this
  have h2 : ‖y‖ ^ 2 ≤ (1 + ((m : ℝ) - 1) * ε) * S := by
    have e : ‖y‖ ^ 2 = ‖inner ℂ y y‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have e2 : inner ℂ y y = ∑ i ∈ L, ∑ j ∈ L,
        (starRingEnd ℂ) (inner ℂ (ψ i) x) * (inner ℂ (ψ j) x * inner ℂ (ψ i) (ψ j)) := by
      rw [hy, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_smul_left, inner_smul_right]
    have hterm : ∀ i ∈ L, ∀ j ∈ L,
        ‖(starRingEnd ℂ) (inner ℂ (ψ i) x) * (inner ℂ (ψ j) x * inner ℂ (ψ i) (ψ j))‖ ≤
          ε * (a i ^ 2 + a j ^ 2) / 2 + (if i = j then a i ^ 2 - ε * a i ^ 2 else 0) := by
      intro i hi j hj
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      show a i * (a j * ‖inner ℂ (ψ i) (ψ j)‖) ≤ _
      by_cases h : i = j
      · subst h
        rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hψ i hi]
        simp only [RCLike.ofReal_one, one_pow, norm_one, mul_one]
        apply le_of_eq; ring
      · rw [if_neg h, add_zero]
        have hg := hε i hi j hj h
        have h3 : a i * (a j * ‖inner ℂ (ψ i) (ψ j)‖) ≤ a i * a j * ε := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hg (mul_nonneg (ha0 i) (ha0 j))
        have h4 : a i * a j ≤ (a i ^ 2 + a j ^ 2) / 2 := by nlinarith [sq_nonneg (a i - a j)]
        have h5 := mul_le_mul_of_nonneg_left h4 hε0
        linarith
    rw [e, e2]
    calc ‖∑ i ∈ L, ∑ j ∈ L,
          (starRingEnd ℂ) (inner ℂ (ψ i) x) * (inner ℂ (ψ j) x * inner ℂ (ψ i) (ψ j))‖
        ≤ ∑ i ∈ L, ∑ j ∈ L, (ε * (a i ^ 2 + a j ^ 2) / 2 +
            (if i = j then a i ^ 2 - ε * a i ^ 2 else 0)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hterm i hi j hj))
      _ = (1 + ((L.card : ℝ) - 1) * ε) * S := by
          have e3 : ∀ i ∈ L, ∑ j ∈ L, (ε * (a i ^ 2 + a j ^ 2) / 2 +
              (if i = j then a i ^ 2 - ε * a i ^ 2 else 0)) =
              (ε * L.card / 2 + 1 - ε) * a i ^ 2 + ε * S / 2 := by
            intro i hi
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi,
              ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul]
            ring
          rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (1 + ((m : ℝ) - 1) * ε) * S := by
          apply mul_le_mul_of_nonneg_right _ hS0
          have := mul_le_mul_of_nonneg_right hcr hε0
          linarith
  have h3 : ‖y‖ ≤ (1 + ((m : ℝ) - 1) * ε) * ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg y) with h0 | h0
    · rw [← h0]; exact mul_nonneg hK (norm_nonneg _)
    · have h3 : ‖y‖ * ‖y‖ ≤ (1 + ((m : ℝ) - 1) * ε) * ‖x‖ * ‖y‖ := by
        have := mul_le_mul_of_nonneg_left h1 hK
        nlinarith
      exact le_of_mul_le_mul_right h3 h0
  calc ∑ p ∈ L, ‖inner ℂ (ψ p) x‖ ^ 2 = S := rfl
    _ ≤ ‖x‖ * ‖y‖ := h1
    _ ≤ ‖x‖ * ((1 + ((m : ℝ) - 1) * ε) * ‖x‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = _ := by ring

/-- embedding into Euclidean space -/
noncomputable def toE {ι : Type} [Fintype ι] (u : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 u

lemma inner_toE {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    inner ℂ (toE u) (toE v) = star u ⬝ᵥ v := by
  simp [toE, PiLp.inner_apply, dotProduct, mul_comm]

lemma norm_toE {ι : Type} [Fintype ι] (u : ι → ℂ) : ‖toE u‖ ^ 2 = ∑ z, ‖u z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

lemma star_dot_self {ι : Type} [Fintype ι] (w : ι → ℂ) :
    (star w ⬝ᵥ w).re = ∑ j, ‖w j‖ ^ 2 := by
  have : star w ⬝ᵥ w = ((∑ j, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  rw [this, Complex.ofReal_re]

lemma probOf_outer {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (φ : ι → ℂ) :
    probOf M (outer φ φ) = (star φ ⬝ᵥ M *ᵥ φ).re := by
  unfold probOf outer
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- core bound for one PSD effect. -/
lemma core {ι P : Type} [Fintype ι] [DecidableEq ι] [DecidableEq P] (M : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (L : Finset P) (φ : P → ι → ℂ) (hφ : ∀ p ∈ L, star (φ p) ⬝ᵥ φ p = 1)
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ p ∈ L, ∀ p' ∈ L, p ≠ p' → ‖star (φ p) ⬝ᵥ φ p'‖ ≤ ε) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : L.card ≤ m) :
    ∑ p ∈ L, (star (φ p) ⬝ᵥ M *ᵥ φ p).re ≤ (1 + ((m : ℝ) - 1) * ε) * M.trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hq : ∀ p, (star (φ p) ⬝ᵥ (star B * B) *ᵥ φ p).re = ∑ j, ‖(B *ᵥ φ p) j‖ ^ 2 := by
    intro p
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose,
      ← Matrix.star_mulVec, star_dot_self]
  have hentry : ∀ p j, ‖(B *ᵥ φ p) j‖ = ‖inner ℂ (toE (φ p)) (toE (star (B j)))‖ := by
    intro p j
    rw [← norm_inner_symm, inner_toE, star_star]
    rfl
  have htr : (star B * B).trace.re = ∑ j, ‖toE (star (B j))‖ ^ 2 := by
    have : (star B * B).trace = ((∑ j, ∑ z, ‖B j z‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
      rw [RCLike.star_def, Complex.conj_mul']
    rw [this, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_toE]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp
  simp_rw [hq, hentry]
  rw [Finset.sum_comm, htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine bessel L (fun p => toE (φ p)) ?_ ε hε0 ?_ m hm1 hm _
  · intro p hp
    have h := norm_toE (φ p)
    have h2 := star_dot_self (φ p)
    rw [hφ p hp, Complex.one_re] at h2
    rw [← h2] at h
    have h0 := norm_nonneg (toE (φ p))
    nlinarith
  · intro p hp p' hp' hne
    rw [inner_toE]
    exact hε p hp p' hp' hne

end Sol

open QTimeLock in
open scoped Matrix in
theorem solution {k n : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : OverlapLE U ε) (p : ℕ) (hp : 0 < p)
    (M : Finset (Pairs k n) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ) (hM : IsPOVM M)
    (hMp : ∀ L : Finset (Pairs k n), p < L.card → M L = 0) :
    listWinProb U M ≤ (1 + ((p : ℝ) - 1) * ε) / (2 : ℝ) ^ k := by
  classical
  have hunit : ∀ q : Pairs k n, star (hiddenVec U q) ⬝ᵥ hiddenVec U q = 1 := by
    intro q
    unfold hiddenVec
    have hu : star (U q.1) * U q.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 (hU q.1)
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, hu, Matrix.one_mulVec]
    simp [ket, dotProduct]
  have hK : 0 ≤ 1 + ((p : ℝ) - 1) * ε := by
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have := mul_nonneg (sub_nonneg.2 h1) hε0
    linarith
  have hL : ∀ L : Finset (Pairs k n),
      ∑ q ∈ L, probOf (M L) (outer (hiddenVec U q) (hiddenVec U q)) ≤
        (1 + ((p : ℝ) - 1) * ε) * (M L).trace.re := by
    intro L
    simp_rw [Sol.probOf_outer]
    rcases Nat.lt_or_ge p L.card with h | h
    · rw [hMp L h]
      simp
    · exact Sol.core (M L) (hM.1 L) L (hiddenVec U) (fun q _ => hunit q) ε hε0
        (fun q _ q' _ hne => hε q q' hne) p hp h
  have htr : ∑ L : Finset (Pairs k n), (M L).trace.re = (2 : ℝ) ^ n := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hM.2, Matrix.trace_one]
    simp
    exact_mod_cast Complex.ofReal_re ((2 : ℝ) ^ n)
  have hcard : (Fintype.card (Pairs k n) : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ n := by
    simp [Pairs, ZMod.card]
  unfold listWinProb avg
  rw [hcard, Finset.sum_comm' (s' := fun L => L) (t' := Finset.univ) (by simp)]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_le_div_iff₀ (by positivity) h2k]
  calc (∑ L : Finset (Pairs k n),
          ∑ q ∈ L, probOf (M L) (outer (hiddenVec U q) (hiddenVec U q))) * 2 ^ k
      ≤ (∑ L : Finset (Pairs k n), (1 + ((p : ℝ) - 1) * ε) * (M L).trace.re) * 2 ^ k :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun L _ => hL L) h2k.le
    _ = (1 + ((p : ℝ) - 1) * ε) * (2 ^ k * 2 ^ n) := by
        rw [← Finset.mul_sum, htr]; ring
