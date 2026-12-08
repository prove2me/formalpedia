-- Prove2me | solution 2 for QTimeLock.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:15:35.063207+00:00
-- url     : https://prove2.me/submissions/868b07d0-c224-4634-a04b-ee3ffed0bea6

import Mathlib
import Definitions.hex_98.hex_e8.Def_QTimeLock_Experiments

set_option autoImplicit false

open scoped Matrix ComplexOrder MatrixOrder

namespace QTimeLock.Lem53

/-- Schur-test bound on a quadratic form with unit diagonal and `ε`-small off-diagonal. -/
theorem quad_bound {P : Type} [DecidableEq P] (L : Finset P) (a : P → ℝ) (w : P → P → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, w i i ≤ 1) (ho : ∀ i j, i ≠ j → w i j ≤ ε) :
    ∑ i ∈ L, ∑ j ∈ L, a i * a j * w i j ≤ (1 + ((L.card : ℝ) - 1) * ε) * ∑ i ∈ L, a i ^ 2 := by
  have h1 : ∀ i j, a i * a j * w i j ≤
      (a i ^ 2 + a j ^ 2) / 2 * (ε + if i = j then 1 - ε else 0) := by
    intro i j
    have hw : w i j ≤ ε + if i = j then 1 - ε else 0 := by
      by_cases h : i = j
      · subst h; simpa using hd i
      · simpa [h] using ho i j h
    have hw0 : 0 ≤ ε + if i = j then 1 - ε else 0 := by
      by_cases h : i = j <;> simp [h, hε]
    calc a i * a j * w i j ≤ a i * a j * (ε + if i = j then 1 - ε else 0) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (ha i) (ha j))
      _ ≤ (a i ^ 2 + a j ^ 2) / 2 * (ε + if i = j then 1 - ε else 0) := by
          apply mul_le_mul_of_nonneg_right _ hw0
          nlinarith [sq_nonneg (a i - a j)]
  have hrow : ∀ i ∈ L, ∑ j ∈ L, (ε + if i = j then 1 - ε else 0) =
      1 + ((L.card : ℝ) - 1) * ε := by
    intro i hi
    simp [Finset.sum_add_distrib, hi]
    ring
  have hcol : ∀ j ∈ L, ∑ i ∈ L, (ε + if i = j then 1 - ε else 0) =
      1 + ((L.card : ℝ) - 1) * ε := by
    intro j hj
    simp [Finset.sum_add_distrib, hj]
    ring
  calc ∑ i ∈ L, ∑ j ∈ L, a i * a j * w i j
      ≤ ∑ i ∈ L, ∑ j ∈ L, (a i ^ 2 + a j ^ 2) / 2 * (ε + if i = j then 1 - ε else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (∑ i ∈ L, a i ^ 2 / 2 * ∑ j ∈ L, (ε + if i = j then 1 - ε else 0)) +
        ∑ j ∈ L, a j ^ 2 / 2 * ∑ i ∈ L, (ε + if i = j then 1 - ε else 0) := by
        have e2 : ∑ j ∈ L, ∑ i ∈ L, a j ^ 2 / 2 * (ε + if i = j then 1 - ε else 0) =
            ∑ i ∈ L, ∑ j ∈ L, a j ^ 2 / 2 * (ε + if i = j then 1 - ε else 0) := Finset.sum_comm
        simp only [Finset.mul_sum]
        rw [e2]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (1 + ((L.card : ℝ) - 1) * ε) * ∑ i ∈ L, a i ^ 2 := by
        have r1 : ∑ i ∈ L, a i ^ 2 / 2 * ∑ j ∈ L, (ε + if i = j then 1 - ε else 0) =
            ∑ i ∈ L, a i ^ 2 / 2 * (1 + ((L.card : ℝ) - 1) * ε) :=
          Finset.sum_congr rfl fun i hi => by rw [hrow i hi]
        have r2 : ∑ j ∈ L, a j ^ 2 / 2 * ∑ i ∈ L, (ε + if i = j then 1 - ε else 0) =
            ∑ j ∈ L, a j ^ 2 / 2 * (1 + ((L.card : ℝ) - 1) * ε) :=
          Finset.sum_congr rfl fun j hj => by rw [hcol j hj]
        rw [r1, r2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Corollary 5.2 as a bound on the quadratic form of `∑_{i∈L} |ψᵢ⟩⟨ψᵢ|`. -/
theorem form_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : Type} [DecidableEq P] (L : Finset P) (hL : L.Nonempty) (ψ : P → E)
    (hψ : ∀ i, ‖ψ i‖ = 1) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ i j, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖ ≤ ε) (x : E) :
    ∑ i ∈ L, ‖inner ℂ (ψ i) x‖ ^ 2 ≤ (1 + ((L.card : ℝ) - 1) * ε) * ‖x‖ ^ 2 := by
  set K : ℝ := 1 + ((L.card : ℝ) - 1) * ε with hK
  have hK0 : 0 ≤ K := by
    have : (1 : ℝ) ≤ L.card := by exact_mod_cast hL.card_pos
    have := mul_nonneg (sub_nonneg.2 this) hε0
    linarith
  set c : P → ℂ := fun i => inner ℂ (ψ i) x with hc
  set y : E := ∑ i ∈ L, c i • ψ i with hy
  have h1 : ∑ i ∈ L, ‖c i‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    have : inner ℂ x y = ((∑ i ∈ L, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [hy, inner_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, ← inner_conj_symm x (ψ i)]
      simp only [hc]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have h2 : ‖inner ℂ x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
    rw [this, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)] at h2
    exact h2
  have h2 : ‖y‖ ^ 2 ≤ ∑ i ∈ L, ∑ j ∈ L, ‖c i‖ * ‖c j‖ * ‖inner ℂ (ψ i) (ψ j)‖ := by
    have e : inner ℂ y y =
        ∑ i ∈ L, ∑ j ∈ L, (starRingEnd ℂ) (c i) * c j * inner ℂ (ψ i) (ψ j) := by
      rw [hy, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]
      ring
    have : ‖y‖ ^ 2 = ‖inner ℂ y y‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [this, e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp
  have h3 := quad_bound L (fun i => ‖c i‖) (fun i j => ‖inner ℂ (ψ i) (ψ j)‖) ε hε0
    (fun i => norm_nonneg _) (fun i => by
      rw [inner_self_eq_norm_sq_to_K]; simp [hψ i]) hε
  have h4 : ‖y‖ ^ 2 ≤ K * (‖x‖ * ‖y‖) :=
    h2.trans (h3.trans (mul_le_mul_of_nonneg_left h1 hK0))
  have h5 : ‖y‖ ≤ K * ‖x‖ := by
    by_cases hz : ‖y‖ = 0
    · rw [hz]; exact mul_nonneg hK0 (norm_nonneg _)
    · have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have : ‖y‖ * ‖y‖ ≤ (K * ‖x‖) * ‖y‖ := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  calc ∑ i ∈ L, ‖c i‖ ^ 2 ≤ ‖x‖ * ‖y‖ := h1
    _ ≤ ‖x‖ * (K * ‖x‖) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
    _ = K * ‖x‖ ^ 2 := by ring

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem braket_eq_inner (u v : Q → ℂ) :
    braket u v = inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ Q) (WithLp.toLp 2 v) := by
  rw [EuclideanSpace.inner_toLp_toLp, braket, dotProduct_comm]

theorem norm_sq_toLp (x : Q → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Q)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]

theorem norm_toLp_of_unit (v : Q → ℂ) (hv : braket v v = 1) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ Q)‖ = 1 := by
  have h : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ Q)‖ ^ 2 =
      RCLike.re (inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ Q) (WithLp.toLp 2 v)) :=
    norm_sq_eq_re_inner _
  rw [← braket_eq_inner, hv] at h
  simp only [RCLike.one_re] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ Q)]

/-- The matrix form: for unit vectors with pairwise overlaps at most `ε`, and `|L| ≤ p`. -/
theorem form_bound_vec {P : Type} [DecidableEq P] (L : Finset P) (ψ : P → Q → ℂ)
    (hψ : ∀ i, braket (ψ i) (ψ i) = 1) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ i j, i ≠ j → ‖braket (ψ i) (ψ j)‖ ≤ ε) (p : ℕ) (hp : 0 < p) (hLp : L.card ≤ p)
    (x : Q → ℂ) :
    ∑ i ∈ L, ‖braket (ψ i) x‖ ^ 2 ≤ (1 + ((p : ℝ) - 1) * ε) * ∑ i, ‖x i‖ ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hx0 : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp only [Finset.sum_empty]
    exact mul_nonneg (by nlinarith) hx0
  · have h := form_bound L hL (fun i => (WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ Q))
      (fun i => norm_toLp_of_unit _ (hψ i)) ε hε0
      (fun i j hij => by rw [← braket_eq_inner]; exact hε i j hij) (WithLp.toLp 2 x)
    simp only [← braket_eq_inner, norm_sq_toLp] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hx0)
    have : (L.card : ℝ) ≤ p := by exact_mod_cast hLp
    nlinarith

theorem outer_mulVec (u v w : Q → ℂ) : outer u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [outer, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `K·I − ∑_{i∈L}|ψᵢ⟩⟨ψᵢ|` is positive semidefinite. -/
theorem psd_diff {P : Type} [DecidableEq P] (L : Finset P) (ψ : P → Q → ℂ) (K : ℝ)
    (h : ∀ x : Q → ℂ, ∑ i ∈ L, ‖braket (ψ i) x‖ ^ 2 ≤ K * ∑ i, ‖x i‖ ^ 2) :
    ((K : ℂ) • (1 : Matrix Q Q ℂ) - ∑ i ∈ L, outer (ψ i) (ψ i)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      outer, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply, star_sub, star_sum,
      star_mul', star_star, smul_eq_mul]
    congr 1
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · exact Finset.sum_congr rfl fun i _ => by ring
  · have e : star x ⬝ᵥ ((K : ℂ) • (1 : Matrix Q Q ℂ) - ∑ i ∈ L, outer (ψ i) (ψ i)) *ᵥ x =
        ((K * ∑ i, ‖x i‖ ^ 2 - ∑ i ∈ L, ‖braket (ψ i) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_sum]
      push_cast
      congr 1
      · congr 1
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [outer_mulVec, dotProduct_smul, smul_eq_mul]
        have : star x ⬝ᵥ ψ i = (starRingEnd ℂ) (braket (ψ i) x) := by
          simp only [braket, dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def,
            Complex.conj_conj]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, ← braket, mul_comm, Complex.conj_mul']
    rw [e]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (h x))

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg (M N : Matrix Q Q ℂ) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    0 ≤ (M * N).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have h : (star B * B * N).trace = (B * N * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h]
  exact (Complex.nonneg_iff.1 (hN.mul_mul_conjTranspose_same B).trace_nonneg).1

end QTimeLock.Lem53

open QTimeLock QTimeLock.Lem53 in
theorem solution {k n : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : OverlapLE U ε) (p : ℕ) (hp : 0 < p)
    (M : Finset (Pairs k n) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ) (hM : IsPOVM M)
    (hMp : ∀ L : Finset (Pairs k n), p < L.card → M L = 0) :
    listWinProb U M ≤ (1 + ((p : ℝ) - 1) * ε) / (2 : ℝ) ^ k := by
  classical
  set K : ℝ := 1 + ((p : ℝ) - 1) * ε with hK
  -- the hidden states are unit vectors
  have hunit : ∀ q : Pairs k n, braket (hiddenVec U q) (hiddenVec U q) = 1 := by
    intro q
    have h1 : (U q.1)ᴴ * U q.1 = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.1 (hU q.1)
      rwa [Matrix.star_eq_conjTranspose] at this
    simp only [braket, hiddenVec]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
    simp [dotProduct, ket]
  -- per-outcome bound
  have hL : ∀ L : Finset (Pairs k n),
      (M L * ∑ q ∈ L, outer (hiddenVec U q) (hiddenVec U q)).trace.re ≤ K * (M L).trace.re := by
    intro L
    by_cases hc : p < L.card
    · rw [hMp L hc]; simp
    · have hpsd := psd_diff L (hiddenVec U) K (fun x =>
        form_bound_vec L (hiddenVec U) hunit ε hε0 hε p hp (not_lt.1 hc) x)
      have := trace_mul_nonneg _ _ (hM.1 L) hpsd
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at this
      linarith
  -- exchange the order of summation
  have hswap : ∑ q : Pairs k n, ∑ L ∈ Finset.univ.filter (fun L : Finset (Pairs k n) => q ∈ L),
        probOf (M L) (outer (hiddenVec U q) (hiddenVec U q)) =
      ∑ L : Finset (Pairs k n),
        (M L * ∑ q ∈ L, outer (hiddenVec U q) (hiddenVec U q)).trace.re := by
    simp only [Finset.sum_filter, probOf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_filter]
    congr 1
    ext q; simp
  have htr : ∑ L : Finset (Pairs k n), (M L).trace.re = (2 : ℝ) ^ n := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hM.2, Matrix.trace_one]
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have : ((2 ^ n : ℕ) : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hcard : (Fintype.card (Pairs k n) : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ n := by
    simp [ZMod.card]
  unfold listWinProb avg
  rw [hswap, hcard]
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) h2k]
  calc (∑ L : Finset (Pairs k n),
          (M L * ∑ q ∈ L, outer (hiddenVec U q) (hiddenVec U q)).trace.re) * 2 ^ k
      ≤ (∑ L : Finset (Pairs k n), K * (M L).trace.re) * 2 ^ k :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun L _ => hL L) h2k.le
    _ = K * (2 ^ k * 2 ^ n) := by rw [← Finset.mul_sum, htr]; ring
