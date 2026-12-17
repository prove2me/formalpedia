-- Prove2me | solution 1 for GEGIAMP.Relative.lemma_8_16
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-17T09:27:54.495604+00:00
-- url     : https://prove2.me/submissions/df858e09-0d54-4916-b54f-12e9863b9a17

import Mathlib
import Definitions.hex_af.hex_f9.Def_GEGIAMP_Relative_Model

open MeasureTheory ProbabilityTheory OAI.ZeroTemperatureSK
open scoped ENNReal NNReal Topology

open GEGIAMP GEGIAMP.Relative

/- Helper lemmas for Lemma 8.16 (energy loss from clipping).
   Method: polarization identity H A f − H A v = ½ (f−v)ᵀ A (f+v) for symmetric A,
   then Cauchy–Schwarz, the operator-norm bound ‖A·u‖ ≤ ‖A‖·‖u‖, and ‖f+v‖ ≤ ‖f‖+‖v‖;
   the factor 1/N is rewritten via (√N)² = N. -/

/-- Bridge from the model's `vnorm` to the Euclidean norm of `EuclideanSpace ℝ (Fin N)`. -/
theorem vnorm_eq_norm {N : ℕ} (x : Fin N → ℝ) :
    vnorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N))‖ := by
  simp [vnorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, pow_two]

/-- The vector norm is nonnegative. -/
theorem vnorm_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ vnorm x := by
  rw [vnorm_eq_norm]
  exact norm_nonneg _

/-- Triangle inequality for the vector norm. -/
theorem vnorm_add_le {N : ℕ} (x y : Fin N → ℝ) : vnorm (x + y) ≤ vnorm x + vnorm y := by
  simp only [vnorm_eq_norm]
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 y)

namespace P2MHole01_412fea88
theorem solution {N : ℕ} (u w : Fin N → ℝ) : |∑ i : Fin N, u i * w i| ≤ vnorm u * vnorm w := by
  have hsum : inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin N)) = ∑ i : Fin N, u i * w i := by
    simp [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    |∑ i : Fin N, u i * w i| = ‖inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin N))‖ := by
      rw [← hsum]
      simp
    _ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin N))‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin N))‖ :=
      norm_inner_le_norm _ _
    _ = vnorm u * vnorm w := by
      rw [vnorm_eq_norm, vnorm_eq_norm]
end P2MHole01_412fea88

/-- Cauchy–Schwarz for the Euclidean inner product written as a plain sum. -/
theorem cauchy_scalar {N : ℕ} (u w : Fin N → ℝ) :
    |∑ i, u i * w i| ≤ vnorm u * vnorm w := by
  (first | exact P2MHole01_412fea88.solution u w | (apply P2MHole01_412fea88.solution <;> assumption))

namespace P2MHole02_b775bb80
/-- The two mixed sums are equal for symmetric `A` (swap indices). -/
private theorem mixedSumsEq {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : IsSymm A) (f v : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, f i * v j * A i j = ∑ i : Fin N, ∑ j : Fin N, v i * f j * A i j := by
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, f i * v j * A j i := by
      apply Finset.sum_congr rfl
      intro i
      intro _
      apply Finset.sum_congr rfl
      intro j
      intro _
      rw [hA i j]
    _ = ∑ j : Fin N, ∑ i : Fin N, f i * v j * A j i := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin N, ∑ j : Fin N, f j * v i * A i j := rfl
    _ = ∑ i : Fin N, ∑ j : Fin N, v i * f j * A i j := by
      apply Finset.sum_congr rfl
      intro i
      intro _
      apply Finset.sum_congr rfl
      intro j
      intro _
      ring

/-- The antisymmetric part vanishes in the double sum for symmetric `A`. -/
private theorem crossVanishes {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : IsSymm A) (f v : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (f i * v j - v i * f j) * A i j = 0 := by
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, (f i * v j * A i j - v i * f j * A i j) := by
      apply Finset.sum_congr rfl
      intro i
      intro _
      apply Finset.sum_congr rfl
      intro j
      intro _
      ring
    _ = ∑ i : Fin N, (∑ j : Fin N, f i * v j * A i j - ∑ j : Fin N, v i * f j * A i j) := by
      apply Finset.sum_congr rfl
      intro i
      intro _
      rw [Finset.sum_sub_distrib]
    _ = ∑ i : Fin N, ∑ j : Fin N, f i * v j * A i j - ∑ i : Fin N, ∑ j : Fin N, v i * f j * A i j := by
      rw [Finset.sum_sub_distrib]
    _ = 0 := by
      rw [mixedSumsEq A hA f v, sub_self]

/-- `xᵀAx - yᵀAy = (x-y)ᵀ(x+y)` up to the vanishing antisymmetric part. -/
private theorem mixedRewrite {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : IsSymm A) (f v : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (f i * f j - v i * v j) * A i j =
        ∑ i : Fin N, ∑ j : Fin N, (f i - v i) * (f j + v j) * A i j := by
  calc
    _ = ∑ i : Fin N, ∑ j : Fin N, ((f i - v i) * (f j + v j) - (f i * v j - v i * f j)) * A i j := by
      apply Finset.sum_congr rfl
      intro i
      intro _
      apply Finset.sum_congr rfl
      intro j
      intro _
      ring
    _ = ∑ i : Fin N,
        ∑ j : Fin N, ((f i - v i) * (f j + v j) * A i j - (f i * v j - v i * f j) * A i j) := by
      apply Finset.sum_congr rfl
      intro i
      intro _
      apply Finset.sum_congr rfl
      intro j
      intro _
      ring
    _ = ∑ i : Fin N,
        (∑ j : Fin N, (f i - v i) * (f j + v j) * A i j - ∑ j : Fin N, (f i * v j - v i * f j) * A i j) := by
      apply Finset.sum_congr rfl
      intro i
      intro _
      rw [Finset.sum_sub_distrib]
    _ = ∑ i : Fin N, ∑ j : Fin N, (f i - v i) * (f j + v j) * A i j -
        ∑ i : Fin N, ∑ j : Fin N, (f i * v j - v i * f j) * A i j := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ i : Fin N, ∑ j : Fin N, (f i - v i) * (f j + v j) * A i j := by
      rw [crossVanishes A hA f v, sub_zero]

theorem solution {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : IsSymm A) (f v : Fin N → ℝ) (hv : v = clipVec f) :
  H A f - H A v = (1 / 2 : ℝ) * ∑ i : Fin N, (f i - v i) * ∑ j : Fin N, A i j * (f j + v j) := by
  calc
    H A f - H A v = (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, f i * A i j * f j -
        ∑ i : Fin N, ∑ j : Fin N, v i * A i j * v j) := by
      simp only [H]
      ring
    _ = (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (f i * f j - v i * v j) * A i j := by
      have hD : ∑ i : Fin N, ∑ j : Fin N, (f i * f j - v i * v j) * A i j =
          ∑ i : Fin N, ∑ j : Fin N, (f i * A i j * f j - v i * A i j * v j) := by
        apply Finset.sum_congr rfl
        intro i
        intro _
        apply Finset.sum_congr rfl
        intro j
        intro _
        ring
      have hE : ∑ i : Fin N, ∑ j : Fin N, (f i * A i j * f j - v i * A i j * v j) =
          ∑ i : Fin N, (∑ j : Fin N, f i * A i j * f j - ∑ j : Fin N, v i * A i j * v j) := by
        apply Finset.sum_congr rfl
        intro i
        intro _
        rw [Finset.sum_sub_distrib]
      have hF : ∑ i : Fin N, (∑ j : Fin N, f i * A i j * f j - ∑ j : Fin N, v i * A i j * v j) =
          ∑ i : Fin N, ∑ j : Fin N, f i * A i j * f j -
            ∑ i : Fin N, ∑ j : Fin N, v i * A i j * v j := by
        rw [Finset.sum_sub_distrib]
      rw [hD, ← hF, ← hE]
    _ = (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (f i - v i) * (f j + v j) * A i j := by
      rw [mixedRewrite A hA f v]
    _ = (1 / 2 : ℝ) * ∑ i : Fin N, (f i - v i) * ∑ j : Fin N, A i j * (f j + v j) := by
      have hFin : ∑ i : Fin N, ∑ j : Fin N, (f i - v i) * (f j + v j) * A i j =
          ∑ i : Fin N, (f i - v i) * ∑ j : Fin N, A i j * (f j + v j) := by
        apply Finset.sum_congr rfl
        intro i
        intro _
        rw [Finset.mul_sum (f := fun j : Fin N => A i j * (f j + v j))]
        apply Finset.sum_congr rfl
        intro j
        intro _
        ring
      rw [hFin]
end P2MHole02_b775bb80

/-- Polarization: for symmetric `A`, `H A f − H A v = ½ (f−v)ᵀ A (f+v)`, as in (8.84). -/
theorem h_energy_diff {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : IsSymm A) (f v : Fin N → ℝ)
    (hv : v = clipVec f) :
    H A f - H A v = (1 / 2) * ∑ i, (f i - v i) * (∑ j, A i j * (f j + v j)) := by
  (first | exact P2MHole02_b775bb80.solution A hA f v hv | (apply P2MHole02_b775bb80.solution <;> assumption))

namespace P2MHole03_56ca81e5
theorem solution {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : IsSymm A) (u : Fin N → ℝ) :
  (vnorm fun (i : Fin N) => ∑ j : Fin N, A i j * u j) ≤ opNorm A * vnorm u := by
  have hu : vnorm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin N))‖ := by
    exact vnorm_eq_norm u
  have hv : vnorm (fun i : Fin N => ∑ j, A i j * u j) =
      ‖(WithLp.toLp 2 (fun i => ∑ j, A i j * u j) : EuclideanSpace ℝ (Fin N))‖ := by
    exact vnorm_eq_norm _
  have hmul : (Matrix.of A).mulVec u = fun i => ∑ j, A i j * u j := by
    ext i
    simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.of_apply]
  have hto : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin N) (Matrix.of A)
      (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin N)) =
      (WithLp.toLp 2 ((Matrix.of A).mulVec u) : EuclideanSpace ℝ (Fin N)) := by
    exact Matrix.toEuclideanCLM_toLp (Matrix.of A) u
  have hb : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin N) (Matrix.of A)
        (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin N))‖ ≤
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin N) (Matrix.of A)
        : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ *
        ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin N))‖ := by
    exact ContinuousLinearMap.le_opNorm _ _
  have hop : opNorm A =
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin N) (Matrix.of A)
        : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ := by
    rw [opNorm]
  rw [hv, ← hmul, ← hto, hop, hu]
  exact ContinuousLinearMap.le_opNorm _ _
end P2MHole03_56ca81e5

-- riskiest
/-- Operator-norm bound for the matrix–vector product: `‖A·u‖ ≤ ‖A‖·‖u‖`, where
`opNorm A` is the operator norm of `Matrix.toEuclideanCLM (Matrix.of A)`. -/
theorem opnorm_matvec_le {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : IsSymm A) (u : Fin N → ℝ) :
    vnorm (fun i => ∑ j, A i j * u j) ≤ opNorm A * vnorm u := by
  (first | exact P2MHole03_56ca81e5.solution A hA u | (apply P2MHole03_56ca81e5.solution <;> assumption))

/- **Lemma 8.16** (energy loss from clipping; Herman, Chakrabarti, Kim, Ozgul (2026), arXiv:2611.05446v1, SHA-256 ea6508af…5658e, p. 58). For symmetric `A` and
`v = clip(f, [−1,1]^N)`,
`|H_N(f) − H_N(v)|/N ≤ (‖A‖/2) (‖f − v‖/√N) ((‖f‖ + ‖v‖)/√N)` (8.84). -/
theorem solution (N : ℕ) (A : Fin N → Fin N → ℝ) (hA : IsSymm A) (f : Fin N → ℝ) :
    |H A f - H A (clipVec f)| / N ≤
      opNorm A / 2 * (vnorm (fun i => f i - clipVec f i) / Real.sqrt N) *
        ((vnorm f + vnorm (clipVec f)) / Real.sqrt N) := by
  set v := clipVec f with hv
  set S := fun i => ∑ j, A i j * (f j + v j) with hS
  set a := vnorm (fun i => f i - v i) with ha
  set b := opNorm A with hb
  set c := vnorm f + vnorm v with hc
  have ha0 : 0 ≤ a := vnorm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have h1 : H A f - H A v = (1 / 2) * ∑ i, (f i - v i) * S i :=
    by simpa using h_energy_diff A hA f v hv
  have h2 : |∑ i, (f i - v i) * S i| ≤ a * vnorm S :=
    by simpa [a] using cauchy_scalar (fun i => f i - v i) S
  have h3 : vnorm S ≤ b * vnorm (fun i => f i + v i) :=
    by simpa [b] using opnorm_matvec_le A hA (fun i => f i + v i)
  have h4 : vnorm (fun i => f i + v i) ≤ c := by
    have : (fun i => f i + v i) = f + v := by ext; simp
    rw [this]
    simpa [c] using vnorm_add_le f v
  by_cases hN : (N : ℝ) = 0
  · have hN0 : N = 0 := Nat.cast_eq_zero.mp hN
    subst hN0
    simp [H]
  · have hNn : 0 < (N : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hN)
    have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
    have hdiff : |∑ i, (f i - v i) * S i| ≤ a * b * c := by
      calc
        |∑ i, (f i - v i) * S i| ≤ a * vnorm S := h2
        _ ≤ a * (b * vnorm (fun i => f i + v i)) := mul_le_mul_of_nonneg_left h3 ha0
        _ = (a * b) * vnorm (fun i => f i + v i) := by ring
        _ ≤ a * b * c := mul_le_mul_of_nonneg_left h4 hab
    have hH : |H A f - H A v| ≤ (1 / 2) * a * b * c := by
      have h : (1 / 2) * a * b * c = (1 / 2) * (a * b * c) := by ring
      rw [h1, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 from by norm_num), h]
      exact mul_le_mul_of_nonneg_left hdiff (by norm_num)
    set s := Real.sqrt (N : ℝ) with hs
    have hNsq : (N : ℝ) = s * s := by
      rw [← Real.sqrt_mul_self (Nat.cast_nonneg N), Real.sqrt_mul (Nat.cast_nonneg N)]
    calc
      |H A f - H A v| / N ≤ ((1 / 2) * a * b * c) / N := by gcongr
      _ = b / 2 * (a / s) * (c / s) := by rw [hNsq]; ring
      _ = opNorm A / 2 * (vnorm (fun i => f i - clipVec f i) / Real.sqrt N) *
            ((vnorm f + vnorm (clipVec f)) / Real.sqrt N) := by
        simp only [hs, ha, hb, hc, hv]
