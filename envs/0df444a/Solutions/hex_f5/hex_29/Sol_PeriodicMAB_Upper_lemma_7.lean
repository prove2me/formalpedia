-- Prove2me | solution 1 for PeriodicMAB.Upper.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:21:08.919748+00:00
-- url     : https://prove2.me/submissions/b29dd26d-da7f-4a94-8d08-8676cfd22fa5

import Mathlib
import Definitions.hex_16.hex_be.Def_PeriodicMAB_Upper_Model
import Definitions.hex_81.hex_a6.Def_PeriodicMAB_Upper_Spectral
import Theorems.hex_43.hex_37.Thm_PeriodicMAB_Upper_epsTilde_sup_tail_grid

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace PeriodicMAB.Upper.GridAux

/-- `e(t) = exp(2πit)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * t) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_ee (t : ℝ) : (starRingEnd ℂ) (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma ee_int (k : ℤ) : ee k = 1 := by
  unfold ee; rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

lemma ee_zero : ee 0 = 1 := by simp [ee]

/-- Orthogonality of the `M`-th roots of unity. -/
lemma sum_ee_int (M : ℕ) (hM : 0 < M) (k : ℤ) (hk : |k| < M) :
    ∑ j ∈ range M, ee (k * j / M) = if k = 0 then (M : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [ee_zero]
  · set ζ := ee (k / M) with hζdef
    have hpow : ∀ j : ℕ, ee (k * j / M) = ζ ^ j := by
      intro j; simp only [ζ, ee]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hζM : ζ ^ M = 1 := by
      rw [← hpow M]
      have : (k : ℝ) * M / M = k := by field_simp
      rw [this]; exact ee_int k
    have hζ1 : ζ ≠ 1 := by
      intro h1
      simp only [ζ, ee] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨N, hN⟩ := h1
      have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (((k : ℝ) / M : ℝ) : ℂ) = ((N : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hne
        rw [hN]; push_cast; ring
      have h3 : (k : ℝ) / M = N := by exact_mod_cast h2
      have h4 : |(k : ℝ)| < M := by exact_mod_cast hk
      have h5 : |(N : ℝ)| < 1 := by
        rw [← h3, abs_div, abs_of_pos hMpos, div_lt_one hMpos]; exact h4
      have h6 : N = 0 := by
        have : |N| < 1 := by exact_mod_cast h5
        exact Int.abs_lt_one_iff.mp this
      rw [h6] at h3
      simp at h3
      rcases h3 with h3 | h3
      · exact h (by exact_mod_cast h3)
      · omega
    rw [geom_sum_eq hζ1, hζM, sub_self, zero_div]

/-- The one-sided trigonometric polynomial `P(v) = ∑_{i<n} c_i e(-iv)`. -/
noncomputable def poly (c : ℕ → ℂ) (n : ℕ) (v : ℝ) : ℂ := ∑ i ∈ range n, c i * ee (-(v * i))

/-- Dirichlet kernel `D_L(φ) = ∑_{x<L} e(xφ)`. -/
noncomputable def dir (L : ℕ) (φ : ℝ) : ℂ := ∑ x ∈ range L, ee (x * φ)

lemma conj_dir (L : ℕ) (φ : ℝ) :
    (starRingEnd ℂ) (dir L φ) = ∑ y ∈ range L, ee (-(y * φ)) := by
  simp [dir, map_sum, conj_ee]

/-- The inner orthogonality evaluation used twice below. -/
lemma sum_ee_shift (M : ℕ) (hM : 0 < M) (v : ℝ) (k : ℤ) (hk : |k| < M) :
    ∑ j ∈ range M, ee (k * ((j : ℝ) / M - v)) =
      if k = 0 then (M : ℂ) else 0 := by
  have : ∀ j : ℕ, ee (k * ((j : ℝ) / M - v)) = ee (-(k * v)) * ee (k * j / M) := by
    intro j; rw [← ee_add]; congr 1; ring
  simp_rw [this, ← Finset.mul_sum, sum_ee_int M hM k hk]
  split_ifs with h
  · subst h; simp [ee_zero]
  · simp

/-- Discrete Parseval for the Dirichlet kernel. -/
lemma parseval_dir (M L : ℕ) (hM : 0 < M) (hL : L ≤ M) (v : ℝ) :
    ∑ j ∈ range M, ‖dir L ((j : ℝ) / M - v)‖ ^ 2 = (M : ℝ) * L := by
  have key : ∑ j ∈ range M, (dir L ((j : ℝ) / M - v) * (starRingEnd ℂ) (dir L ((j : ℝ) / M - v)))
      = (M : ℂ) * L := by
    simp_rw [conj_dir, dir, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ x ∈ range L, ∑ j ∈ range M, ∑ y ∈ range L,
        ee (x * ((j : ℝ) / M - v)) * ee (-(y * ((j : ℝ) / M - v)))
        = ∑ y ∈ range L, if x = y then (M : ℂ) else 0 := by
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      have hxy : |((x : ℤ) - y)| < M := by
        simp only [Finset.mem_range] at hx hy
        rw [abs_lt]; constructor <;> omega
      have e1 : ∑ j ∈ range M, ee (x * ((j : ℝ) / M - v)) * ee (-(y * ((j : ℝ) / M - v)))
          = ∑ j ∈ range M, ee (((x : ℤ) - y : ℤ) * ((j : ℝ) / M - v)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← ee_add]; congr 1; push_cast; ring
      rw [e1, sum_ee_shift M hM v ((x : ℤ) - y) hxy]
      simp [sub_eq_zero]
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_ite_of_true (fun x hx => Finset.mem_range.mp hx)]
    simp [mul_comm]
  have h2 : ∀ j ∈ range M, (dir L ((j : ℝ) / M - v) * (starRingEnd ℂ) (dir L ((j : ℝ) / M - v)))
      = ((‖dir L ((j : ℝ) / M - v)‖ ^ 2 : ℝ) : ℂ) := by
    intro j _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl h2] at key
  exact_mod_cast key


lemma triple_sum {ι κ ρ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset ρ)
    (f : ι → ℂ) (g : κ → ℂ) (h : ρ → ℂ) :
    (∑ i ∈ s, f i) * (∑ x ∈ t, g x) * (∑ y ∈ u, h y) =
      ∑ i ∈ s, ∑ x ∈ t, ∑ y ∈ u, f i * g x * h y := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]

/-- The interpolation identity: `a M P(v) = ∑_j P(j/M) D_M(j/M - v) conj(D_a(j/M - v))`,
`a = M - n + 1`. -/
lemma interp_identity (n M : ℕ) (hn : 1 ≤ n) (hM : n ≤ M) (c : ℕ → ℂ) (v : ℝ) :
    ((M - n + 1 : ℕ) : ℂ) * M * poly c n v =
      ∑ j ∈ range M, poly c n ((j : ℝ) / M) * dir M ((j : ℝ) / M - v) *
        (starRingEnd ℂ) (dir (M - n + 1) ((j : ℝ) / M - v)) := by
  have hM0 : 0 < M := by omega
  simp_rw [conj_dir, poly, dir, triple_sum]
  -- move the sum over `j` innermost
  rw [Finset.sum_comm]
  have step : ∀ i ∈ range n, ∑ j ∈ range M, ∑ x ∈ range M, ∑ y ∈ range (M - n + 1),
      c i * ee (-((j : ℝ) / M * i)) * ee (x * ((j : ℝ) / M - v)) *
        ee (-(y * ((j : ℝ) / M - v)))
      = ((M - n + 1 : ℕ) : ℂ) * M * (c i * ee (-(v * i))) := by
    intro i hi
    rw [Finset.sum_comm]
    have inner : ∀ x ∈ range M, ∑ j ∈ range M, ∑ y ∈ range (M - n + 1),
        c i * ee (-((j : ℝ) / M * i)) * ee (x * ((j : ℝ) / M - v)) *
          ee (-(y * ((j : ℝ) / M - v)))
        = ∑ y ∈ range (M - n + 1), if x = y + i then (M : ℂ) * (c i * ee (-(v * i))) else 0 := by
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [Finset.mem_range] at hi hx hy
      have hk : |((x : ℤ) - y - i)| < M := by
        rw [abs_lt]; constructor <;> omega
      have e1 : ∀ j : ℕ, c i * ee (-((j : ℝ) / M * i)) * ee (x * ((j : ℝ) / M - v)) *
          ee (-(y * ((j : ℝ) / M - v)))
          = c i * ee (-(v * i)) * ee (((x : ℤ) - y - i : ℤ) * ((j : ℝ) / M - v)) := by
        intro j
        rw [mul_assoc, mul_assoc, mul_assoc, ← ee_add, ← ee_add, ← ee_add]
        congr 2; push_cast; ring
      simp_rw [e1, ← Finset.mul_sum, sum_ee_shift M hM0 v _ hk]
      by_cases hxy : x = y + i
      · rw [if_pos (by omega), if_pos hxy]; ring
      · rw [if_neg (by omega), if_neg hxy]; ring
    rw [Finset.sum_congr rfl inner, Finset.sum_comm]
    have inner2 : ∀ y ∈ range (M - n + 1), ∑ x ∈ range M,
        (if x = y + i then (M : ℂ) * (c i * ee (-(v * i))) else 0)
        = (M : ℂ) * (c i * ee (-(v * i))) := by
      intro y hy
      simp only [Finset.mem_range] at hi hy
      rw [Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr (by omega))]
    rw [Finset.sum_congr rfl inner2]
    simp; ring
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum]

/-- **Grid bound.** For `M ≥ n ≥ 1` there is a grid point `j/M` with
`|P(v)|² (M - n + 1) ≤ M |P(j/M)|²`. -/
lemma grid_bound (n M : ℕ) (hn : 1 ≤ n) (hM : n ≤ M) (c : ℕ → ℂ) (v : ℝ) :
    ∃ j ∈ range M, ‖poly c n v‖ ^ 2 * ((M - n + 1 : ℕ) : ℝ) ≤
      M * ‖poly c n ((j : ℝ) / M)‖ ^ 2 := by
  have hM0 : 0 < M := by omega
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (range M)
    (fun j : ℕ => ‖poly c n ((j : ℝ) / M)‖) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨j0, hj0, ?_⟩
  set a : ℕ := M - n + 1 with ha
  set Q := ‖poly c n ((j0 : ℝ) / M)‖
  have hQ : 0 ≤ Q := norm_nonneg _
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  -- triangle inequality on the identity
  have h1 : (a : ℝ) * M * ‖poly c n v‖ ≤
      Q * ∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖ := by
    have := congrArg norm (interp_identity n M hn hM c v)
    rw [norm_mul, norm_mul] at this
    simp only [Complex.norm_natCast] at this
    rw [this, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have := hmax j hj
    calc ‖poly c n ((j : ℝ) / M)‖ * ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖
        ≤ Q * ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖ := by gcongr
      _ = Q * (‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖) := by ring
  -- Cauchy–Schwarz and Parseval
  have h2 : (∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖) ^ 2 ≤
      ((M : ℝ) * M) * ((M : ℝ) * a) := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (range M)
      (fun j : ℕ => ‖dir M ((j : ℝ) / M - v)‖) (fun j : ℕ => ‖dir a ((j : ℝ) / M - v)‖)
    rw [parseval_dir M M hM0 le_rfl v, parseval_dir M a hM0 (by omega) v] at cs
    exact cs
  have hS0 : 0 ≤ ∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hP0 : 0 ≤ ‖poly c n v‖ := norm_nonneg _
  have h3 : ((a : ℝ) * M * ‖poly c n v‖) ^ 2 ≤ Q ^ 2 * (((M : ℝ) * M) * ((M : ℝ) * a)) := by
    calc ((a : ℝ) * M * ‖poly c n v‖) ^ 2
        ≤ (Q * ∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖) ^ 2 := by
          gcongr
      _ = Q ^ 2 * (∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖) ^ 2 := by
          ring
      _ ≤ Q ^ 2 * (((M : ℝ) * M) * ((M : ℝ) * a)) := by gcongr
  -- divide by `a M² a`
  have h4 : ((a : ℝ) * M) ^ 2 * (‖poly c n v‖ ^ 2 * a) ≤ ((a : ℝ) * M) ^ 2 * (M * Q ^ 2) := by
    nlinarith
  have hpos : 0 < ((a : ℝ) * M) ^ 2 := by positivity
  exact le_of_mul_le_mul_left h4 hpos

end PeriodicMAB.Upper.GridAux

namespace PeriodicMAB.Upper.LeakAux

lemma abs_sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x + k * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  simp

lemma block_eq_Ico' (n k : ℕ) : block n k = Ico (n * k + 1) (n * k + 1 + n) := by
  unfold block; ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro h <;>
    constructor <;> nlinarith [h.1, h.2]

lemma norm_exp_sub_one (x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  congr 2; ring

/-- The geometric-sum identity `|∑_{s ∈ block} e(θ s)| · |sin πθ| = |sin πnθ|`. -/
lemma norm_geom_block (n k : ℕ) (θ : ℝ) :
    ‖∑ s ∈ block n k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (s : ℂ))‖ *
      |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * n * θ)| := by
  set z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) with hz
  have hs : ∀ s : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (s : ℂ)) = z ^ s := by
    intro s; rw [hz, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hs]
  rw [block_eq_Ico', Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hpa : ∀ i : ℕ, z ^ (n * k + 1 + i) = z ^ (n * k + 1) * z ^ i := fun i => pow_add _ _ _
  simp_rw [hpa]
  rw [← Finset.mul_sum, norm_mul, norm_pow]
  have hz1 : ‖z‖ = 1 := by
    rw [hz, show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hz1, one_pow, one_mul]
  have hg := geom_sum_mul z n
  have h1 : ‖z - 1‖ = 2 * |Real.sin (Real.pi * θ)| := norm_exp_sub_one θ
  have h2 : ‖z ^ n - 1‖ = 2 * |Real.sin (Real.pi * n * θ)| := by
    rw [hz, ← Complex.exp_nat_mul,
      show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((n * θ : ℝ) : ℂ) by push_cast; ring,
      norm_exp_sub_one]
    ring_nf
  have := congrArg norm hg
  rw [norm_mul, h1, h2] at this
  linarith

/-- Norm identity for a frequency component:
`|µ̃_{k,j}(v)| · n |sin πθ| = |b_j| |sin πnθ|` with `θ = j/p − v`. -/
lemma norm_muTildeJ_mul (μk : ℕ → ℝ) (p n k j : ℕ) (v : ℝ) (hn : 1 ≤ n) :
    ‖muTildeJ μk p n k j v‖ * (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) =
      ‖fourierCoeff μk p j‖ * |Real.sin (Real.pi * n * ((j : ℝ) / p - v))| := by
  unfold muTildeJ
  rw [← Finset.mul_sum, norm_mul, norm_mul]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have := norm_geom_block n k ((j : ℝ) / p - v)
  rw [norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (n : ℝ) * (‖fourierCoeff μk p j‖ *
        ‖∑ s ∈ block n k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((j : ℝ) / p - v : ℝ) : ℂ) * (s : ℂ))‖) * (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)
      = ‖fourierCoeff μk p j‖ * (‖∑ s ∈ block n k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((j : ℝ) / p - v : ℝ) : ℂ) * (s : ℂ))‖ * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := by
        field_simp
    _ = _ := by rw [this]

/-- Crude bound `|µ̃_{k,j}(v)| ≤ |b_j| / (n |sin πθ|)`. -/
lemma norm_muTildeJ_le (μk : ℕ → ℝ) (p n k j : ℕ) (v : ℝ) (hn : 1 ≤ n)
    (hs : Real.sin (Real.pi * ((j : ℝ) / p - v)) ≠ 0) :
    ‖muTildeJ μk p n k j v‖ ≤
      ‖fourierCoeff μk p j‖ / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * |Real.sin (Real.pi * ((j : ℝ) / p - v))| :=
    mul_pos hnpos (abs_pos.2 hs)
  rw [le_div_iff₀ hpos, norm_muTildeJ_mul μk p n k j v hn]
  have := Real.abs_sin_le_one (Real.pi * n * ((j : ℝ) / p - v))
  have := norm_nonneg (fourierCoeff μk p j)
  nlinarith

/-! ### The constants `A_j` -/

lemma sinc_le_inv (x : ℝ) (hx : 0 < x) : |Real.sin (Real.pi * x)| / (Real.pi * x) ≤ 1 / (Real.pi * x) := by
  have : 0 < Real.pi * x := mul_pos Real.pi_pos hx
  gcongr; exact Real.abs_sin_le_one _

lemma Aj_bdd (j : ℕ) (hj : 1 ≤ j) :
    BddAbove ((fun ν : ℝ => |Real.sin (Real.pi * ν)| / (Real.pi * ν)) '' Set.Icc (j : ℝ) (j + 1)) := by
  refine ⟨1 / Real.pi, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hν1 : 1 ≤ ν := le_trans hj' hν.1
  refine (sinc_le_inv ν (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by positivity) Real.pi_pos]; nlinarith [Real.pi_pos]

lemma le_Aj_of_mem (j : ℕ) (hj : 1 ≤ j) (ν : ℝ) (hν : ν ∈ Set.Icc (j : ℝ) (j + 1)) :
    |Real.sin (Real.pi * ν)| / (Real.pi * ν) ≤ Aj j :=
  le_csSup (Aj_bdd j hj) ⟨ν, hν, rfl⟩

/-- For `x ≥ J ≥ 1`: `|sin πx|/(πx) ≤ A_J`. -/
lemma sinc_le_Aj (J : ℕ) (hJ : 1 ≤ J) (x : ℝ) (hx : (J : ℝ) ≤ x) :
    |Real.sin (Real.pi * x)| / (Real.pi * x) ≤ Aj J := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hx0 : 0 ≤ x := by linarith
  set t : ℕ := ⌊x⌋₊ - J
  have hfl : J ≤ ⌊x⌋₊ := Nat.le_floor hx
  have ht : (t : ℝ) = (⌊x⌋₊ : ℝ) - J := by
    simp only [t]; rw [Nat.cast_sub hfl]
  set y : ℝ := x - t
  have hy1 : (J : ℝ) ≤ y := by
    simp only [y]; rw [ht]; linarith [Nat.floor_le hx0]
  have hy2 : y ≤ J + 1 := by
    simp only [y]; rw [ht]; linarith [Nat.lt_floor_add_one x]
  have hsin : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    have : Real.pi * x = Real.pi * y + ((t : ℤ) : ℝ) * Real.pi := by
      simp only [y]; push_cast; ring
    rw [this, abs_sin_add_int_mul_pi]
  have hyx : y ≤ x := by simp only [y]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hy0 : 0 < y := by linarith
  calc |Real.sin (Real.pi * x)| / (Real.pi * x) = |Real.sin (Real.pi * y)| / (Real.pi * x) := by
        rw [hsin]
    _ ≤ |Real.sin (Real.pi * y)| / (Real.pi * y) := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos Real.pi_pos hy0)
        exact mul_le_mul_of_nonneg_left hyx Real.pi_pos.le
    _ ≤ Aj J := le_Aj_of_mem J hJ y ⟨hy1, hy2⟩

lemma Aj_lower (J : ℕ) (hJ : 1 ≤ J) : 1 / (Real.pi * (J + 1 / 2)) ≤ Aj J := by
  have h := le_Aj_of_mem J hJ ((J : ℝ) + 1 / 2) ⟨by linarith, by linarith⟩
  have hs : |Real.sin (Real.pi * ((J : ℝ) + 1 / 2))| = 1 := by
    rw [show Real.pi * ((J : ℝ) + 1 / 2) = (J : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    simp
  rw [hs] at h; exact h

lemma Aj_nonneg (J : ℕ) (hJ : 1 ≤ J) : 0 ≤ Aj J :=
  le_trans (by positivity) (Aj_lower J hJ)

lemma Aj_anti (J J' : ℕ) (hJ : 1 ≤ J) (hJJ' : J ≤ J') : Aj J' ≤ Aj J := by
  apply csSup_le
  · exact ⟨_, ⟨(J' : ℝ), ⟨le_rfl, by linarith⟩, rfl⟩⟩
  · rintro _ ⟨ν, hν, rfl⟩
    exact sinc_le_Aj J hJ ν (le_trans (by exact_mod_cast hJJ') hν.1)

end PeriodicMAB.Upper.LeakAux

namespace PeriodicMAB.Upper.LeakAux

lemma inv_comb_le (x y l : ℝ) (hx : 0 < x) (hy : 0 < y) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    1 / (l * x + (1 - l) * y) ≤ l / x + (1 - l) / y := by
  have hpos : 0 < l * x + (1 - l) * y := by
    rcases eq_or_lt_of_le hl0 with h | h
    · subst h; simp [hy]
    · have : 0 ≤ (1 - l) * y := mul_nonneg (by linarith) hy.le
      have : 0 < l * x := mul_pos h hx
      linarith
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ hpos (mul_pos hx hy)]
  have h1 : 0 ≤ l * (1 - l) := mul_nonneg hl0 (by linarith)
  nlinarith [mul_nonneg h1 (sq_nonneg (x - y))]

/-- Convexity of `1/sin` on `(0, π)`: moving two points apart with the same midpoint
increases `1/sin a + 1/sin b`. -/
lemma csc_pair_le (A B a : ℝ) (hA : 0 < A) (hAa : A ≤ a) (haB : a ≤ B) (hB : B < Real.pi) :
    1 / Real.sin a + 1 / Real.sin (A + B - a) ≤ 1 / Real.sin A + 1 / Real.sin B := by
  rcases eq_or_lt_of_le (hAa.trans haB) with hAB | hAB
  · have ha : a = A := le_antisymm (hAB ▸ haB) hAa
    subst ha; rw [← hAB]; ring_nf; rfl
  set l := (B - a) / (B - A) with hl
  have hBA : 0 < B - A := by linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hBA.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hBA]; linarith
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi (by linarith) hB
  have hmemA : A ∈ Set.Icc 0 Real.pi := ⟨hA.le, by linarith⟩
  have hmemB : B ∈ Set.Icc 0 Real.pi := ⟨by linarith, hB.le⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have ea : l * A + (1 - l) * B = a := by rw [hl]; field_simp; ring
  have eb : (1 - l) * A + l * B = A + B - a := by rw [hl]; field_simp; ring
  have h1 : l * Real.sin A + (1 - l) * Real.sin B ≤ Real.sin a := by
    have := hconc.2 hmemA hmemB hl0 (by linarith : 0 ≤ 1 - l) (by ring)
    simpa [smul_eq_mul, ea] using this
  have h2 : (1 - l) * Real.sin A + l * Real.sin B ≤ Real.sin (A + B - a) := by
    have := hconc.2 hmemA hmemB (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    simpa [smul_eq_mul, eb] using this
  have hp1 : 0 < l * Real.sin A + (1 - l) * Real.sin B := by
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; simp [hsB]
    · nlinarith [mul_pos h hsA, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - l) hsB.le]
  have hp2 : 0 < (1 - l) * Real.sin A + l * Real.sin B := by
    rcases eq_or_lt_of_le hl1 with h | h
    · rw [h]; simp [hsB]
    · nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - l) hsA, mul_nonneg hl0 hsB.le]
  have k1 : 1 / Real.sin a ≤ l / Real.sin A + (1 - l) / Real.sin B :=
    (one_div_le_one_div_of_le hp1 h1).trans (inv_comb_le _ _ l hsA hsB hl0 hl1)
  have k2 : 1 / Real.sin (A + B - a) ≤ (1 - l) / Real.sin A + l / Real.sin B := by
    have hc := inv_comb_le (Real.sin A) (Real.sin B) (1 - l) hsA hsB (by linarith) (by linarith)
    rw [show (1 : ℝ) - (1 - l) = l by ring] at hc
    exact (one_div_le_one_div_of_le hp2 h2).trans hc
  have : l / Real.sin A + (1 - l) / Real.sin B + ((1 - l) / Real.sin A + l / Real.sin B)
      = 1 / Real.sin A + 1 / Real.sin B := by ring
  linarith

lemma sin_ge_mul (w c : ℝ) (hw : 0 ≤ w) (hc : w ^ 2 / 6 ≤ 1 - c) : c * w ≤ Real.sin w := by
  have := Real.sin_ge_sub_cube hw
  nlinarith [mul_le_mul_of_nonneg_left hc hw]

lemma sin_ge_cos_bound (w : ℝ) : 1 - (Real.pi / 2 - w) ^ 2 / 2 ≤ Real.sin w := by
  rw [← Real.cos_pi_div_two_sub]; exact Real.one_sub_sq_div_two_le_cos

/-- The key trigonometric inequality `csc A + csc B ≤ 2π/(A+B)` in the three regimes used. -/
lemma csc_K (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B) (hB : B ≤ Real.pi / 2)
    (h : (A = Real.pi / 6 ∧ B = Real.pi / 2) ∨ (B = 3 * A ∧ A ≤ Real.pi / 8) ∨
      4 * (B - A) ≤ A + B) :
    1 / Real.sin A + 1 / Real.sin B ≤ 2 * Real.pi / (A + B) := by
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hAB0 : 0 < A + B := by linarith
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hA8⟩ | hr
  · rw [Real.sin_pi_div_six, Real.sin_pi_div_two]
    have : 2 * Real.pi / (Real.pi / 6 + Real.pi / 2) = 3 := by field_simp; ring
    rw [this]; norm_num
  · -- m = 1, p ≥ 4
    have h1 : (97 / 100) * A ≤ Real.sin A := sin_ge_mul A _ hA.le (by nlinarith)
    have h2 : (76 / 100) * (3 * A) ≤ Real.sin (3 * A) :=
      sin_ge_mul (3 * A) _ (by linarith) (by nlinarith)
    have q1 : 0 < (97 / 100) * A := by linarith
    have q2 : 0 < (76 / 100) * (3 * A) := by linarith
    have e1 : 1 / Real.sin A ≤ 1 / ((97 / 100) * A) := one_div_le_one_div_of_le q1 h1
    have e2 : 1 / Real.sin (3 * A) ≤ 1 / ((76 / 100) * (3 * A)) := one_div_le_one_div_of_le q2 h2
    have e3 : 1 / ((97 / 100) * A) + 1 / ((76 / 100) * (3 * A)) ≤ 2 * Real.pi / (A + 3 * A) := by
      rw [div_add_div _ _ q1.ne' q2.ne', div_le_div_iff₀ (mul_pos q1 q2) (by linarith)]
      nlinarith [sq_nonneg A, mul_pos hA hA]
    linarith
  · by_cases hB12 : B ≤ 6 / 5
    · have h1 : (76 / 100) * A ≤ Real.sin A := sin_ge_mul A _ hA.le (by nlinarith)
      have h2 : (76 / 100) * B ≤ Real.sin B := sin_ge_mul B _ (by linarith) (by nlinarith)
      have q1 : 0 < (76 / 100) * A := by linarith
      have q2 : 0 < (76 / 100) * B := by linarith
      have e1 : 1 / Real.sin A ≤ 1 / ((76 / 100) * A) := one_div_le_one_div_of_le q1 h1
      have e2 : 1 / Real.sin B ≤ 1 / ((76 / 100) * B) := one_div_le_one_div_of_le q2 h2
      have e3 : 1 / ((76 / 100) * A) + 1 / ((76 / 100) * B) ≤ 2 * Real.pi / (A + B) := by
        rw [div_add_div _ _ q1.ne' q2.ne', div_le_div_iff₀ (mul_pos q1 q2) hAB0]
        have hq : (A + B) ^ 2 ≤ 64 / 15 * (A * B) := by nlinarith
        nlinarith [mul_pos hA (show 0 < B by linarith)]
      linarith
    · push_neg at hB12
      by_cases hA1 : A < 1
      · have h1 : (5 / 6) * A ≤ Real.sin A := sin_ge_mul A _ hA.le (by nlinarith)
        have h2 : 93 / 100 ≤ Real.sin B := by
          have := sin_ge_cos_bound B
          have hx0 : 0 ≤ Real.pi / 2 - B := by linarith
          have hx1 : Real.pi / 2 - B ≤ 3708 / 10000 := by linarith
          nlinarith [mul_le_mul hx1 hx1 hx0 (by norm_num)]
        have q1 : 0 < (5 / 6) * A := by linarith
        have e1 : 1 / Real.sin A ≤ 1 / ((5 / 6) * A) := one_div_le_one_div_of_le q1 h1
        have e2 : 1 / Real.sin B ≤ 1 / (93 / 100) := one_div_le_one_div_of_le (by norm_num) h2
        have e3 : 1 / ((5 / 6) * A) + 1 / (93 / 100) ≤ 2 * Real.pi / (A + B) := by
          have hB' : A + B ≤ 8 / 3 * A := by linarith
          have : 3 * Real.pi / (4 * A) ≤ 2 * Real.pi / (A + B) := by
            rw [div_le_div_iff₀ (by linarith) hAB0]; nlinarith
          refine le_trans ?_ this
          rw [div_add_div _ _ q1.ne' (by norm_num), div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
        linarith
      · push_neg at hA1
        set α := Real.pi / 2 - A
        set β := Real.pi / 2 - B
        have hα0 : 0 ≤ α := by simp only [α]; linarith
        have hβ0 : 0 ≤ β := by simp only [β]; linarith
        have hβα : β ≤ α := by simp only [α, β]; linarith
        have hα1 : α ≤ 571 / 1000 := by simp only [α]; linarith
        have h1 : 1 - α ^ 2 / 2 ≤ Real.sin A := sin_ge_cos_bound A
        have h2 : 1 - β ^ 2 / 2 ≤ Real.sin B := sin_ge_cos_bound B
        have hp1 : 0 < 1 - α ^ 2 / 2 := by nlinarith
        have hp2 : 0 < 1 - β ^ 2 / 2 := by nlinarith
        have e1 : 1 / Real.sin A ≤ 1 + 6 / 10 * α ^ 2 := by
          refine (one_div_le_one_div_of_le hp1 h1).trans ?_
          have hα2 : α ^ 2 ≤ 1 / 3 := by nlinarith
          rw [div_le_iff₀ hp1]; nlinarith [mul_nonneg (sq_nonneg α) (by linarith : (0:ℝ) ≤ 1 / 3 - α ^ 2)]
        have e2 : 1 / Real.sin B ≤ 1 + 6 / 10 * β ^ 2 := by
          refine (one_div_le_one_div_of_le hp2 h2).trans ?_
          have hβ2 : β ^ 2 ≤ 1 / 3 := by nlinarith
          rw [div_le_iff₀ hp2]; nlinarith [mul_nonneg (sq_nonneg β) (by linarith : (0:ℝ) ≤ 1 / 3 - β ^ 2)]
        have hsum : A + B = Real.pi - (α + β) := by simp only [α, β]; ring
        have e3 : 2 + 6 / 10 * (α ^ 2 + β ^ 2) ≤ 2 * Real.pi / (A + B) := by
          rw [hsum, le_div_iff₀ (by linarith)]
          nlinarith [mul_nonneg hα0 hβ0, mul_nonneg hα0 hα0, mul_nonneg hβ0 hβ0]
        linarith

end PeriodicMAB.Upper.LeakAux

namespace PeriodicMAB.Upper.LeakAux

/-- Pair bound: `csc(π(m/p − u)) + csc(π(m/p + u)) ≤ p/m` for `1 ≤ m`, `2m < p`,
`|u| ≤ 1/(2p)`. -/
lemma pair_bound (p m : ℕ) (hm : 1 ≤ m) (hmp : 2 * m < p) (u : ℝ)
    (hu : |u| ≤ 1 / (2 * p)) :
    1 / Real.sin (Real.pi * ((m : ℝ) / p - u)) + 1 / Real.sin (Real.pi * ((m : ℝ) / p + u)) ≤
      (p : ℝ) / m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp' : 2 * (m : ℝ) + 1 ≤ p := by exact_mod_cast hmp
  have hpi := Real.pi_pos
  -- reduce to `w = |u| ≥ 0`
  have key : ∀ w : ℝ, 0 ≤ w → w ≤ 1 / (2 * p) →
      1 / Real.sin (Real.pi * ((m : ℝ) / p - w)) + 1 / Real.sin (Real.pi * ((m : ℝ) / p + w)) ≤
        (p : ℝ) / m := by
    intro w hw0 hw1
    set A := Real.pi * (2 * m - 1) / (2 * p)
    set B := Real.pi * (2 * m + 1) / (2 * p)
    have hA : 0 < A := by
      simp only [A]; apply div_pos _ (by positivity); nlinarith
    have hAa : A ≤ Real.pi * ((m : ℝ) / p - w) := by
      simp only [A]
      rw [div_le_iff₀ (by positivity)]
      have : w * (2 * p) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hw1; linarith
      have e : Real.pi * ((m : ℝ) / p - w) * (2 * p) = Real.pi * (2 * m - w * (2 * p)) := by
        field_simp
      rw [e]; nlinarith
    have haB : Real.pi * ((m : ℝ) / p - w) ≤ B := by
      simp only [B]
      rw [le_div_iff₀ (by positivity)]
      have e : Real.pi * ((m : ℝ) / p - w) * (2 * p) = Real.pi * (2 * m - w * (2 * p)) := by
        field_simp
      rw [e]; nlinarith [mul_nonneg hw0 hp.le]
    have hBpi2 : B ≤ Real.pi / 2 := by
      simp only [B]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hBpi : B < Real.pi := by linarith
    have hsum : A + B - Real.pi * ((m : ℝ) / p - w) = Real.pi * ((m : ℝ) / p + w) := by
      simp only [A, B]; field_simp; ring
    have h1 := csc_pair_le A B (Real.pi * ((m : ℝ) / p - w)) hA hAa haB hBpi
    rw [hsum] at h1
    have hAB : A ≤ B := hAa.trans haB
    have hcase : (A = Real.pi / 6 ∧ B = Real.pi / 2) ∨ (B = 3 * A ∧ A ≤ Real.pi / 8) ∨
        4 * (B - A) ≤ A + B := by
      by_cases hm1 : m = 1
      · subst hm1
        by_cases hp3 : p = 3
        · subst hp3; left; simp only [A, B]; constructor <;> push_cast <;> ring
        · right; left
          have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
          simp only [A, B]; push_cast
          constructor
          · ring
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · right; right
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
        simp only [A, B]
        rw [show Real.pi * (2 * m + 1) / (2 * p) - Real.pi * (2 * m - 1) / (2 * p) =
          Real.pi / p by field_simp; ring,
          show Real.pi * (2 * m - 1) / (2 * p) + Real.pi * (2 * m + 1) / (2 * p) =
          2 * Real.pi * m / p by field_simp; ring]
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hp]; nlinarith
    have h2 := csc_K A B hA hAB hBpi2 hcase
    have h3 : 2 * Real.pi / (A + B) = (p : ℝ) / m := by
      simp only [A, B]; field_simp; ring
    linarith
  rcases le_total 0 u with hu0 | hu0
  · exact key u hu0 (by rwa [abs_of_nonneg hu0] at hu)
  · have := key (-u) (by linarith) (by rwa [abs_of_nonpos hu0] at hu)
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
    linarith

/-- The pair bound converted to the constants `A_j`: `(1/n)(csc + csc) ≤ π A_{2mg−1}`. -/
lemma pair_bound_A (n g p m : ℕ) (hg : 1 ≤ g) (hm : 1 ≤ m) (hmp : 2 * m < p)
    (hn : 2 * g * p < n) (u : ℝ) (hu : |u| ≤ (g : ℝ) / n) :
    1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) +
      1 / (n * Real.sin (Real.pi * ((m : ℝ) / p + u))) ≤ Real.pi * Aj (2 * m * g - 1) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : 2 * (g : ℝ) * p < n := by exact_mod_cast hn
  have hu' : |u| ≤ 1 / (2 * p) := by
    refine hu.trans ?_
    rw [div_le_div_iff₀ hnpos (by positivity)]; nlinarith
  have hpb := pair_bound p m hm hmp u hu'
  have hJ : 1 ≤ 2 * m * g - 1 := by
    have : 2 ≤ 2 * m * g := by nlinarith
    omega
  have hJc : ((2 * m * g - 1 : ℕ) : ℝ) = 2 * m * g - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hlow := Aj_lower (2 * m * g - 1) hJ
  rw [hJc] at hlow
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hden : 0 < 2 * (m : ℝ) * g - 1 + 1 / 2 := by nlinarith
  calc 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) +
        1 / (n * Real.sin (Real.pi * ((m : ℝ) / p + u)))
      = (1 / n) * (1 / Real.sin (Real.pi * ((m : ℝ) / p - u)) +
          1 / Real.sin (Real.pi * ((m : ℝ) / p + u))) := by
        simp only [one_div, mul_inv]; ring
    _ ≤ (1 / n) * ((p : ℝ) / m) := by gcongr
    _ ≤ 1 / (2 * m * g - 1 + 1 / 2) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hden]
        nlinarith
    _ = Real.pi * (1 / (Real.pi * (2 * m * g - 1 + 1 / 2))) := by
        field_simp
    _ ≤ Real.pi * Aj (2 * m * g - 1) := by gcongr


/-- Middle term (`2m = p`): `1/(n sin(π(1/2 − u))) ≤ π A_{2mg−1}`. -/
lemma mid_bound_A (n g p m : ℕ) (hg : 1 ≤ g) (hm : 1 ≤ m) (hmp : 2 * m = p)
    (hn : 2 * g * p < n) (u : ℝ) (hu : |u| ≤ (g : ℝ) / n) :
    1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) ≤ Real.pi * Aj (2 * m * g - 1) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : 2 * (g : ℝ) * p < n := by exact_mod_cast hn
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hmp' : 2 * (m : ℝ) = p := by exact_mod_cast hmp
  have hu4 : |u| ≤ 1 / 4 := by
    refine hu.trans ?_
    rw [div_le_div_iff₀ hnpos (by norm_num)]; nlinarith
  have hsin : Real.sin (Real.pi * ((m : ℝ) / p - u)) = Real.cos (Real.pi * u) := by
    have : Real.pi * ((m : ℝ) / p - u) = Real.pi / 2 - Real.pi * u := by
      rw [← hmp']; field_simp
    rw [this, Real.sin_pi_div_two_sub]
  have hcos : 1 / 2 ≤ Real.cos (Real.pi * u) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * u)
    have h2 : (Real.pi * u) ^ 2 ≤ (Real.pi / 4) ^ 2 := by
      rw [mul_pow, div_pow]
      have : u ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu4 2
      nlinarith [sq_nonneg Real.pi]
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  rw [hsin]
  have hJ : 1 ≤ 2 * m * g - 1 := by
    have : 2 ≤ 2 * m * g := by nlinarith
    omega
  have hJc : ((2 * m * g - 1 : ℕ) : ℝ) = 2 * m * g - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hlow := Aj_lower (2 * m * g - 1) hJ
  rw [hJc] at hlow
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hden : 0 < 2 * (m : ℝ) * g - 1 + 1 / 2 := by nlinarith
  calc 1 / (n * Real.cos (Real.pi * u)) ≤ 1 / (n * (1 / 2)) := by
        apply one_div_le_one_div_of_le (by positivity); gcongr
    _ ≤ 1 / (2 * m * g - 1 + 1 / 2) := by
        apply one_div_le_one_div_of_le hden
        have : 2 * (m : ℝ) * g = g * p := by rw [← hmp']; ring
        nlinarith
    _ = Real.pi * (1 / (Real.pi * (2 * m * g - 1 + 1 / 2))) := by field_simp
    _ ≤ Real.pi * Aj (2 * m * g - 1) := by gcongr

/-- **Leakage core.** For `|u| ≤ g/n` and `2gp < n`,
`∑_{m=1}^{p−1} 1/(n sin(π(m/p − u))) ≤ π U₂`. -/
lemma leak_core (n g p : ℕ) (hg : 1 ≤ g) (hp : 1 ≤ p) (hn : 2 * g * p < n) (u : ℝ)
    (hu : |u| ≤ (g : ℝ) / n) :
    ∑ m ∈ Icc 1 (p - 1), 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) ≤
      Real.pi * U2 n g := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set f : ℕ → ℝ := fun m => 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) with hf
  set c : ℕ → ℝ := fun m => Real.pi * Aj (2 * m * g - 1) with hc
  change ∑ m ∈ Icc 1 (p - 1), f m ≤ Real.pi * U2 n g
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (p - 1)) (fun m => 2 * m < p)]
  set L := (Icc 1 (p - 1)).filter (fun m => 2 * m < p) with hL
  set N := (Icc 1 (p - 1)).filter (fun m => ¬ 2 * m < p) with hN
  rw [← Finset.sum_filter_add_sum_filter_not N (fun m => 2 * m = p)]
  set Mid := N.filter (fun m => 2 * m = p) with hMid
  set R := N.filter (fun m => ¬ 2 * m = p) with hR
  have hRL : ∑ m ∈ R, f m = ∑ m ∈ L, f (p - m) := by
    apply Finset.sum_nbij' (fun m => p - m) (fun m => p - m)
    · intro m hm
      simp only [hR, hN, hL, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm ⊢
      omega
    · intro m hm
      simp only [hR, hN, hL, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm ⊢
      omega
    · intro m hm
      simp only [hR, hN, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm
      omega
    · intro m hm
      simp only [hL, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm
      omega
    · intro m hm
      simp only [hR, hN, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm
      congr 1; omega
  have hfpm : ∀ m ∈ L, f (p - m) = 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p + u))) := by
    intro m hm
    simp only [hL, Finset.mem_filter, Finset.mem_Icc] at hm
    simp only [hf]
    rw [Nat.cast_sub (by omega)]
    congr 2
    rw [show Real.pi * (((p : ℝ) - m) / p - u) = Real.pi - Real.pi * ((m : ℝ) / p + u) by
      field_simp; ring, Real.sin_pi_sub]
  have hLb : ∑ m ∈ L, f m + ∑ m ∈ L, f (p - m) ≤ ∑ m ∈ L, c m := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m hm
    rw [hfpm m hm]
    simp only [hL, Finset.mem_filter, Finset.mem_Icc] at hm
    exact pair_bound_A n g p m hg hm.1.1 hm.2 hn u hu
  have hMb : ∑ m ∈ Mid, f m ≤ ∑ m ∈ Mid, c m := by
    apply Finset.sum_le_sum
    intro m hm
    simp only [hMid, hN, Finset.mem_filter, Finset.mem_Icc] at hm
    exact mid_bound_A n g p m hg hm.1.1.1 hm.2 hn u hu
  have hdisj : Disjoint L Mid := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [hL, hMid, hN, Finset.mem_filter] at hm1 hm2
    omega
  have hsub : L ∪ Mid ⊆ Icc 1 ((n - 1) / (4 * g)) := by
    intro m hm
    rw [Finset.mem_union] at hm
    have h : 1 ≤ m ∧ 2 * m ≤ p := by
      rcases hm with hm | hm
      · simp only [hL, Finset.mem_filter, Finset.mem_Icc] at hm; omega
      · simp only [hMid, hN, Finset.mem_filter, Finset.mem_Icc] at hm; omega
    rw [Finset.mem_Icc]
    refine ⟨h.1, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : m * (4 * g) ≤ 2 * g * p := by nlinarith
    omega
  have hcnn : ∀ m ∈ Icc 1 ((n - 1) / (4 * g)), 0 ≤ c m := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hJ : 1 ≤ 2 * m * g - 1 := by
      have : 2 ≤ 2 * m * g := by nlinarith
      omega
    exact mul_nonneg Real.pi_pos.le (Aj_nonneg _ hJ)
  have hU2 : Real.pi * U2 n g = ∑ m ∈ Icc 1 ((n - 1) / (4 * g)), c m := by
    simp only [U2, hc, Finset.mul_sum]
  calc ∑ m ∈ L, f m + (∑ m ∈ Mid, f m + ∑ m ∈ R, f m)
      = (∑ m ∈ L, f m + ∑ m ∈ L, f (p - m)) + ∑ m ∈ Mid, f m := by rw [hRL]; ring
    _ ≤ ∑ m ∈ L, c m + ∑ m ∈ Mid, c m := add_le_add hLb hMb
    _ = ∑ m ∈ L ∪ Mid, c m := (Finset.sum_union hdisj).symm
    _ ≤ ∑ m ∈ Icc 1 ((n - 1) / (4 * g)), c m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hcnn m hm)
    _ = Real.pi * U2 n g := hU2.symm

end PeriodicMAB.Upper.LeakAux

namespace PeriodicMAB.Upper.LeakAux

lemma bigB_nonneg (μk : ℕ → ℝ) (p : ℕ) : 0 ≤ bigB μk p := by
  unfold bigB
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖fourierCoeff μk p j‖) hj)
  · exact le_rfl

lemma norm_coeff_le_bigB (μk : ℕ → ℝ) (p j : ℕ) (hj : j ∈ presentSet μk p) :
    ‖fourierCoeff μk p j‖ ≤ bigB μk p := by
  unfold bigB
  rw [dif_pos ⟨j, hj⟩]
  exact Finset.le_sup' (fun j => ‖fourierCoeff μk p j‖) hj

lemma muTildeJ_eq_zero (μk : ℕ → ℝ) (p n k j : ℕ) (v : ℝ) (hb : fourierCoeff μk p j = 0) :
    muTildeJ μk p n k j v = 0 := by
  unfold muTildeJ; simp [hb]

lemma U2_le_U1 (n g : ℕ) (hg : 1 ≤ g) : U2 n g ≤ U1 n g := by
  unfold U2 U1
  have h1 : ∑ j ∈ Icc 1 ((n - 1) / (4 * g)), Aj (2 * j * g - 1) ≤
      ∑ j ∈ Icc 1 ((n - 1) / (4 * g)), Aj ((2 * (j - 1) + 1) * g) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_Icc] at hj
    apply Aj_anti
    · nlinarith
    · have : (2 * (j - 1) + 1) * g + g = 2 * j * g := by
        have : j - 1 + 1 = j := Nat.sub_add_cancel hj.1
        nlinarith
      omega
  have h2 : ∑ j ∈ Icc 1 ((n - 1) / (4 * g)), Aj ((2 * (j - 1) + 1) * g) =
      ∑ j ∈ range ((n - 1) / (4 * g)), Aj ((2 * j + 1) * g) := by
    apply Finset.sum_nbij' (fun j => j - 1) (fun j => j + 1)
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro j _; omega
    · intro j _; rfl
  have h3 : ∑ j ∈ range ((n - 1) / (4 * g)), Aj ((2 * j + 1) * g) ≤
      ∑ j ∈ range ((n - 2 * g - 1) / (4 * g) + 1), Aj ((2 * j + 1) * g) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      have hg4 : 0 < 4 * g := by omega
      have : (n - 1) / (4 * g) ≤ (n - 2 * g - 1) / (4 * g) + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hg4]
        have hq := Nat.div_add_mod (n - 2 * g - 1) (4 * g)
        have hr := Nat.mod_lt (n - 2 * g - 1) hg4
        have e : 4 * g * ((n - 2 * g - 1) / (4 * g) + 1) =
            4 * g * ((n - 2 * g - 1) / (4 * g)) + 4 * g := by ring
        rw [e]
        generalize 4 * g * ((n - 2 * g - 1) / (4 * g)) = X at *
        omega
      omega
    · intro j _ _
      exact Aj_nonneg _ (by nlinarith)
  linarith

lemma two_g_p_lt (n g p : ℕ) (hA3 : Assumption3Arm n g p) : 2 * g * p < n := by
  obtain ⟨hg, _, hp⟩ := hA3
  have hg0 : (0 : ℝ) < 2 * g := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  rw [lt_div_iff₀ hg0] at hp
  have : ((2 * g * p : ℕ) : ℝ) < n := by push_cast; linarith
  exact_mod_cast this

/-- **Part 2 of Lemma 2.** -/
lemma lemma2_part2 (μk : ℕ → ℝ) (p n g k : ℕ) (hper : IsMinPeriod μk p)
    (hA3 : Assumption3Arm n g p) :
    ∀ v ∈ nbhdV μk p n g,
      ‖∑ j ∈ (range p).filter (fun j : ℕ => (g : ℝ) / n ≤ |(j : ℝ) / p - v|),
          muTildeJ μk p n k j v‖ ≤ Real.pi * bigB μk p * U2 n g := by
  intro v hv
  have hp1 : 1 ≤ p := hper.1
  have hg2 : 2 ≤ g := hA3.1
  have hgp := two_g_p_lt n g p hA3
  have hn1 : 1 ≤ n := by nlinarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg2
  have hgpR : 2 * (g : ℝ) * p < n := by exact_mod_cast hgp
  have hgn : (g : ℝ) / n < 1 / (2 * p) := by
    rw [div_lt_div_iff₀ hnpos (by positivity)]; linarith
  obtain ⟨hv0, hv1⟩ := hv
  simp only [Set.mem_iUnion] at hv1
  obtain ⟨j', hj', hvj⟩ := hv1
  have hj'p : j' < p := by
    have := (Finset.mem_filter.mp hj').1; exact Finset.mem_range.mp this
  set u := v - (j' : ℝ) / p with hu
  have hu_abs : |u| ≤ (g : ℝ) / n := by
    rw [abs_le, hu]; constructor <;> linarith [hvj.1, hvj.2]
  set B := bigB μk p
  have hB0 : 0 ≤ B := bigB_nonneg μk p
  -- bound for each `j ≠ j'`
  have hterm : ∀ j ∈ (range p).erase j',
      ‖muTildeJ μk p n k j v‖ ≤ B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by
    intro j hj
    obtain ⟨hjj', hjp⟩ := Finset.mem_erase.mp hj
    have hjp' : j < p := Finset.mem_range.mp hjp
    by_cases hb : fourierCoeff μk p j = 0
    · rw [muTildeJ_eq_zero μk p n k j v hb, norm_zero]
      exact mul_nonneg hB0 (by positivity)
    · have hjpres : j ∈ presentSet μk p := Finset.mem_filter.mpr ⟨hjp, hb⟩
      -- `sin(π θ) ≠ 0`
      have hs : Real.sin (Real.pi * ((j : ℝ) / p - v)) ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        obtain ⟨z, hz⟩ := h0
        have hz' : (j : ℝ) / p - v = z := by
          have := Real.pi_pos.ne'
          field_simp at hz
          field_simp
          linarith
        -- `j/p − v = j/p − j'/p − u` with `|u| < 1/(2p)` forces `j = j'`
        have hjr : (j : ℝ) - j' - z * p = u * p := by
          rw [hu]; field_simp at hz' ⊢; linarith
        have hup : |u * p| < 1 / 2 := by
          rw [abs_mul, abs_of_pos hpR]
          have := lt_of_le_of_lt hu_abs hgn
          rw [lt_div_iff₀ (by positivity)] at this; linarith
        have hint : ((j : ℤ) - j' - z * p : ℤ) = 0 := by
          have h1 : |(((j : ℤ) - j' - z * p : ℤ) : ℝ)| < 1 := by
            push_cast; rw [hjr]; linarith
          have h2 : |((j : ℤ) - j' - z * p : ℤ)| < 1 := by exact_mod_cast h1
          exact Int.abs_lt_one_iff.mp h2
        have : (j : ℤ) - j' = z * p := by linarith
        have hdvd : (p : ℤ) ∣ (j : ℤ) - j' := ⟨z, by rw [this]; ring⟩
        have hlt : |(j : ℤ) - j'| < p := by rw [abs_lt]; constructor <;> omega
        have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
        omega
      have := norm_muTildeJ_le μk p n k j v hn1 hs
      calc ‖muTildeJ μk p n k j v‖
          ≤ ‖fourierCoeff μk p j‖ / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := this
        _ ≤ B / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := by
            gcongr; exact norm_coeff_le_bigB μk p j hjpres
        _ = B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by ring
  -- the term `j = j'`, if it is in the filter, vanishes
  have hj'zero : (g : ℝ) / n ≤ |(j' : ℝ) / p - v| → ‖muTildeJ μk p n k j' v‖ = 0 := by
    intro hge
    have heq : |(j' : ℝ) / p - v| = (g : ℝ) / n := by
      apply le_antisymm _ hge
      rw [abs_sub_comm]; rw [← hu]; exact hu_abs
    have hmul := norm_muTildeJ_mul μk p n k j' v hn1
    have hsn : |Real.sin (Real.pi * n * ((j' : ℝ) / p - v))| = 0 := by
      rcases abs_eq (by positivity : (0 : ℝ) ≤ (g : ℝ) / n) |>.mp heq with h | h
      · rw [h, show Real.pi * n * ((g : ℝ) / n) = (g : ℕ) * Real.pi by field_simp,
          Real.sin_nat_mul_pi, abs_zero]
      · rw [h, show Real.pi * n * (-((g : ℝ) / n)) = ((-(g : ℤ) : ℤ) : ℝ) * Real.pi by
          push_cast; field_simp, Real.sin_int_mul_pi, abs_zero]
    have hspos : 0 < (n : ℝ) * |Real.sin (Real.pi * ((j' : ℝ) / p - v))| := by
      apply mul_pos hnpos
      rw [abs_pos]
      rcases abs_eq (by positivity : (0 : ℝ) ≤ (g : ℝ) / n) |>.mp heq with h | h
      · rw [h]
        apply (Real.sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
        have : (g : ℝ) / n < 1 := by
          have := hgn; have : 1 / (2 * (p : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
            linarith
          linarith
        nlinarith [Real.pi_pos]
      · rw [h]
        have : (g : ℝ) / n < 1 := by
          have := hgn; have : 1 / (2 * (p : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
            linarith
          linarith
        have hpos : 0 < Real.sin (Real.pi * ((g : ℝ) / n)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        rw [mul_neg, Real.sin_neg]; linarith
    rw [hsn, mul_zero] at hmul
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact absurd h hspos.ne'
  -- assemble
  set F := (range p).filter (fun j : ℕ => (g : ℝ) / n ≤ |(j : ℝ) / p - v|)
  have hsumF : ‖∑ j ∈ F, muTildeJ μk p n k j v‖ ≤
      ∑ j ∈ (range p).erase j', B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by
    refine (norm_sum_le _ _).trans ?_
    set h : ℕ → ℝ := fun j => if j = j' then 0 else
      B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) with hh
    have h1 : ∑ j ∈ F, ‖muTildeJ μk p n k j v‖ ≤ ∑ j ∈ F, h j := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [hh]
      split_ifs with hjj
      · subst hjj; exact (hj'zero (Finset.mem_filter.mp hj).2).le
      · exact hterm j (Finset.mem_erase.mpr ⟨hjj, (Finset.mem_filter.mp hj).1⟩)
    have h2 : ∑ j ∈ F, h j ≤ ∑ j ∈ range p, h j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j _ _; simp only [hh]; split_ifs
      · exact le_rfl
      · exact mul_nonneg hB0 (by positivity)
    have h3 : ∑ j ∈ range p, h j =
        ∑ j ∈ (range p).erase j', B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by
      rw [← Finset.add_sum_erase (range p) h (Finset.mem_range.mpr hj'p)]
      simp only [hh, if_pos rfl, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_erase.mp hj).1]
    linarith
  -- reindex the erased sum by `m = (j − j') mod p`
  have hreindex : ∑ j ∈ (range p).erase j', 1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) =
      ∑ m ∈ Icc 1 (p - 1), 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) := by
    symm
    apply Finset.sum_nbij' (fun m => (j' + m) % p) (fun j => (j + p - j') % p)
    · intro m hm
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range, ne_eq] at hm ⊢
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      intro heq
      have h1 := Nat.mod_add_div (j' + m) p
      rw [heq] at h1
      generalize (j' + m) / p = q at h1
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · subst h0; omega
      · have : p ≤ p * q := Nat.le_mul_of_pos_right p hpos
        omega
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range, ne_eq] at hj ⊢
      obtain ⟨hjj, hjp⟩ := hj
      constructor
      · rcases lt_or_gt_of_ne hjj with h | h
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show j + p - j' = (j - j') + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      · have := Nat.mod_lt (j + p - j') (show 0 < p by omega)
        omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rcases lt_or_ge (j' + m) p with h | h
      · rw [Nat.mod_eq_of_lt h, show j' + m + p - j' = m + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show (j' + m) % p = j' + m - p by
          rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)],
          show j' + m - p + p - j' = m by omega, Nat.mod_eq_of_lt (by omega)]
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_range, ne_eq] at hj
      obtain ⟨hjj, hjp⟩ := hj
      rcases lt_or_gt_of_ne hjj with h | h
      · rw [Nat.mod_eq_of_lt (show j + p - j' < p by omega),
          show j' + (j + p - j') = j + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjp]
      · rw [show j + p - j' = (j - j') + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show j - j' < p by omega), show j' + (j - j') = j by omega,
          Nat.mod_eq_of_lt hjp]
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hq := Nat.mod_add_div (j' + m) p
      set q := (j' + m) / p
      have hcast : (((j' + m) % p : ℕ) : ℝ) = (j' : ℝ) + m - p * q := by
        have : (((j' + m) % p : ℕ) : ℝ) + p * q = j' + m := by exact_mod_cast hq
        linarith
      have harg : Real.pi * ((((j' + m) % p : ℕ) : ℝ) / p - v) =
          Real.pi * ((m : ℝ) / p - u) + ((-(q : ℤ) : ℤ) : ℝ) * Real.pi := by
        rw [hcast, hu]; push_cast; field_simp; ring
      rw [harg, abs_sin_add_int_mul_pi]
      have hpos : 0 < Real.sin (Real.pi * ((m : ℝ) / p - u)) := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
        have hm2 : (m : ℝ) ≤ p - 1 := by
          have : m ≤ p - 1 := hm.2
          have : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp1]; simp
          exact_mod_cast (show (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) by exact_mod_cast hm.2).trans this.le
        have hu2 : |u| < 1 / (2 * p) := lt_of_le_of_lt hu_abs hgn
        rw [abs_lt] at hu2
        apply Real.sin_pos_of_pos_of_lt_pi
        · apply mul_pos Real.pi_pos
          have : 1 / (p : ℝ) ≤ m / p := by gcongr
          have : 1 / (2 * (p : ℝ)) < 1 / p := by
            rw [div_lt_div_iff₀ (by positivity) hpR]; linarith
          linarith
        · have : (m : ℝ) / p ≤ (p - 1) / p := by gcongr
          have : ((p : ℝ) - 1) / p + 1 / (2 * p) < 1 := by
            rw [div_add_div _ _ hpR.ne' (by positivity), div_lt_one (by positivity)]; nlinarith
          nlinarith [Real.pi_pos]
      rw [abs_of_pos hpos]
  have hcore := leak_core n g p (by omega) hp1 hgp u hu_abs
  calc ‖∑ j ∈ F, muTildeJ μk p n k j v‖
      ≤ ∑ j ∈ (range p).erase j', B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) :=
        hsumF
    _ = B * ∑ m ∈ Icc 1 (p - 1), 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) := by
        rw [← Finset.mul_sum, hreindex]
    _ ≤ B * (Real.pi * U2 n g) := by gcongr
    _ = Real.pi * B * U2 n g := by ring

end PeriodicMAB.Upper.LeakAux

namespace PeriodicMAB.Upper.L7Aux

open PeriodicMAB.Upper.GridAux PeriodicMAB.Upper.LeakAux

lemma per_shift (μk : ℕ → ℝ) (p : ℕ) (hper : IsMinPeriod μk p) (t q : ℕ) (ht : 1 ≤ t) :
    μk (t + q * p) = μk t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show t + (q + 1) * p = (t + q * p) + p by ring, hper.2.1 _ (by omega), ih]

/-- Fourier inversion for a `p`-periodic sequence (display (2) of the paper). -/
lemma fourier_inv (μk : ℕ → ℝ) (p : ℕ) (hper : IsMinPeriod μk p) (s : ℕ) (hs : 1 ≤ s) :
    (μk s : ℂ) = ∑ j ∈ range p, fourierCoeff μk p j * ee ((j : ℝ) * s / p) := by
  have hp : 0 < p := hper.1
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  set t0 := (s - 1) % p + 1 with ht0d
  set q := (s - 1) / p with hqd
  have hs0 : s = t0 + q * p := by
    have := Nat.mod_add_div (s - 1) p
    rw [ht0d, hqd]; rw [mul_comm] at this; omega
  have ht0 : t0 ∈ Icc 1 p := by
    simp only [Finset.mem_Icc, ht0d]; have := Nat.mod_lt (s - 1) hp; omega
  have hμ : μk s = μk t0 := by rw [hs0]; exact per_shift μk p hper t0 q (by omega)
  unfold fourierCoeff
  have hterm : ∀ j ∈ range p,
      (1 / (p : ℂ) * ∑ t ∈ Icc 1 p, (μk t : ℂ) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (t : ℂ) / (p : ℂ)))) *
          ee ((j : ℝ) * s / p) =
      1 / (p : ℂ) * ∑ t ∈ Icc 1 p, (μk t : ℂ) * ee ((((t0 : ℤ) - t : ℤ) : ℝ) * j / p) := by
    intro j _
    rw [mul_assoc, Finset.sum_mul]; congr 1
    apply Finset.sum_congr rfl; intro t _
    rw [mul_assoc]; congr 1
    have e1 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (t : ℂ) / (p : ℂ))) =
        ee (-((j : ℝ) * t / p)) := by unfold ee; congr 1; push_cast; ring
    rw [e1, ← ee_add]
    have e2 : -((j : ℝ) * t / p) + (j : ℝ) * s / p =
        (((t0 : ℤ) - t : ℤ) : ℝ) * j / p + (((j * q : ℕ) : ℤ) : ℝ) := by
      rw [hs0]; push_cast; field_simp; ring
    rw [e2, ee_add, ee_int, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ t ∈ Icc 1 p,
      ∑ j ∈ range p, (μk t : ℂ) * ee ((((t0 : ℤ) - t : ℤ) : ℝ) * j / p) =
        if t = t0 then (μk t0 : ℂ) * p else 0 := by
    intro t ht
    simp only [Finset.mem_Icc] at ht ht0
    rw [← Finset.mul_sum, sum_ee_int p hp _ (by rw [abs_lt]; constructor <;> omega)]
    by_cases h : t = t0
    · subst h; simp
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Icc 1 p) t0, if_pos ht0, hμ]
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

lemma muTilde_eq_sum (μk : ℕ → ℝ) (p n k : ℕ) (hper : IsMinPeriod μk p) (v : ℝ) :
    muTilde μk n k v = ∑ j ∈ range p, muTildeJ μk p n k j v := by
  unfold muTilde muTildeJ
  rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s hs
  have hs1 : 1 ≤ s := by simp only [block, Finset.mem_Icc] at hs; omega
  rw [fourier_inv μk p hper s hs1, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [mul_assoc]; congr 1
  unfold ee cexpNeg; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma yTilde_eq {Ω : Type*} (μk : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (n k : ℕ) (v : ℝ) (ω : Ω) :
    yTilde μk ε n k v ω = muTilde μk n k v + epsTilde ε n k v ω := by
  unfold yTilde muTilde epsTilde
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro s _; push_cast; ring

lemma muTildeJ_self (μk : ℕ → ℝ) (p n k j : ℕ) (hn : 1 ≤ n) :
    muTildeJ μk p n k j ((j : ℝ) / p) = fourierCoeff μk p j := by
  unfold muTildeJ
  simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  have hc : (block n k).card = n := by
    unfold block; rw [Nat.card_Icc]; rw [show n * (k + 1) + 1 - (n * k + 1) = n by
      rw [mul_add, mul_one]; omega]
  rw [hc]
  have : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

lemma smallB_le (μk : ℕ → ℝ) (p j : ℕ) (hj : j ∈ presentSet μk p) :
    smallB μk p ≤ ‖fourierCoeff μk p j‖ := by
  unfold smallB
  rw [dif_pos ⟨j, hj⟩]
  exact Finset.inf'_le _ hj

/-- Leakage from all frequencies other than `j'` near `j'/p`: at most `π B U₂`. -/
lemma leak_erase (μk : ℕ → ℝ) (p n g k : ℕ) (hg : 1 ≤ g) (hp1 : 1 ≤ p) (hgp : 2 * g * p < n)
    (j' : ℕ) (hj'p : j' < p) (v : ℝ) (hu_abs' : |v - (j' : ℝ) / p| ≤ (g : ℝ) / n) :
    ∑ j ∈ (range p).erase j', ‖muTildeJ μk p n k j v‖ ≤ Real.pi * bigB μk p * U2 n g := by
  have hn1 : 1 ≤ n := by nlinarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hgpR : 2 * (g : ℝ) * p < n := by exact_mod_cast hgp
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hgn : (g : ℝ) / n < 1 / (2 * p) := by
    rw [div_lt_div_iff₀ hnpos (by positivity)]; linarith
  set u := v - (j' : ℝ) / p with hu
  have hu_abs : |u| ≤ (g : ℝ) / n := hu_abs'
  set B := bigB μk p
  have hB0 : 0 ≤ B := bigB_nonneg μk p
  have hterm : ∀ j ∈ (range p).erase j',
      ‖muTildeJ μk p n k j v‖ ≤ B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by
    intro j hj
    obtain ⟨hjj', hjp⟩ := Finset.mem_erase.mp hj
    have hjp' : j < p := Finset.mem_range.mp hjp
    by_cases hb : fourierCoeff μk p j = 0
    · rw [muTildeJ_eq_zero μk p n k j v hb, norm_zero]
      exact mul_nonneg hB0 (by positivity)
    · have hjpres : j ∈ presentSet μk p := Finset.mem_filter.mpr ⟨hjp, hb⟩
      have hs : Real.sin (Real.pi * ((j : ℝ) / p - v)) ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        obtain ⟨z, hz⟩ := h0
        have hz' : (j : ℝ) / p - v = z := by
          have := Real.pi_pos.ne'
          field_simp at hz
          field_simp
          linarith
        have hjr : (j : ℝ) - j' - z * p = u * p := by
          rw [hu]; field_simp at hz' ⊢; linarith
        have hup : |u * p| < 1 / 2 := by
          rw [abs_mul, abs_of_pos hpR]
          have := lt_of_le_of_lt hu_abs hgn
          rw [lt_div_iff₀ (by positivity)] at this; linarith
        have hint : ((j : ℤ) - j' - z * p : ℤ) = 0 := by
          have h1 : |(((j : ℤ) - j' - z * p : ℤ) : ℝ)| < 1 := by
            push_cast; rw [hjr]; linarith
          have h2 : |((j : ℤ) - j' - z * p : ℤ)| < 1 := by exact_mod_cast h1
          exact Int.abs_lt_one_iff.mp h2
        have : (j : ℤ) - j' = z * p := by linarith
        have hdvd : (p : ℤ) ∣ (j : ℤ) - j' := ⟨z, by rw [this]; ring⟩
        have hlt : |(j : ℤ) - j'| < p := by rw [abs_lt]; constructor <;> omega
        have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
        omega
      have := norm_muTildeJ_le μk p n k j v hn1 hs
      calc ‖muTildeJ μk p n k j v‖
          ≤ ‖fourierCoeff μk p j‖ / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := this
        _ ≤ B / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := by
            gcongr; exact norm_coeff_le_bigB μk p j hjpres
        _ = B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by ring
  have hreindex : ∑ j ∈ (range p).erase j', 1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) =
      ∑ m ∈ Icc 1 (p - 1), 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) := by
    symm
    apply Finset.sum_nbij' (fun m => (j' + m) % p) (fun j => (j + p - j') % p)
    · intro m hm
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range, ne_eq] at hm ⊢
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      intro heq
      have h1 := Nat.mod_add_div (j' + m) p
      rw [heq] at h1
      generalize (j' + m) / p = q at h1
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · subst h0; omega
      · have : p ≤ p * q := Nat.le_mul_of_pos_right p hpos
        omega
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range, ne_eq] at hj ⊢
      obtain ⟨hjj, hjp⟩ := hj
      constructor
      · rcases lt_or_gt_of_ne hjj with h | h
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show j + p - j' = (j - j') + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      · have := Nat.mod_lt (j + p - j') (show 0 < p by omega)
        omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rcases lt_or_ge (j' + m) p with h | h
      · rw [Nat.mod_eq_of_lt h, show j' + m + p - j' = m + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show (j' + m) % p = j' + m - p by
          rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)],
          show j' + m - p + p - j' = m by omega, Nat.mod_eq_of_lt (by omega)]
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_range, ne_eq] at hj
      obtain ⟨hjj, hjp⟩ := hj
      rcases lt_or_gt_of_ne hjj with h | h
      · rw [Nat.mod_eq_of_lt (show j + p - j' < p by omega),
          show j' + (j + p - j') = j + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjp]
      · rw [show j + p - j' = (j - j') + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show j - j' < p by omega), show j' + (j - j') = j by omega,
          Nat.mod_eq_of_lt hjp]
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hq := Nat.mod_add_div (j' + m) p
      set q := (j' + m) / p
      have hcast : (((j' + m) % p : ℕ) : ℝ) = (j' : ℝ) + m - p * q := by
        have : (((j' + m) % p : ℕ) : ℝ) + p * q = j' + m := by exact_mod_cast hq
        linarith
      have harg : Real.pi * ((((j' + m) % p : ℕ) : ℝ) / p - v) =
          Real.pi * ((m : ℝ) / p - u) + ((-(q : ℤ) : ℤ) : ℝ) * Real.pi := by
        rw [hcast, hu]; push_cast; field_simp; ring
      rw [harg, abs_sin_add_int_mul_pi]
      have hpos : 0 < Real.sin (Real.pi * ((m : ℝ) / p - u)) := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
        have hm2 : (m : ℝ) ≤ p - 1 := by
          have : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp1]; simp
          exact_mod_cast (show (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) by exact_mod_cast hm.2).trans this.le
        have hu2 : |u| < 1 / (2 * p) := lt_of_le_of_lt hu_abs hgn
        rw [abs_lt] at hu2
        apply Real.sin_pos_of_pos_of_lt_pi
        · apply mul_pos Real.pi_pos
          have : 1 / (p : ℝ) ≤ m / p := by gcongr
          have : 1 / (2 * (p : ℝ)) < 1 / p := by
            rw [div_lt_div_iff₀ (by positivity) hpR]; linarith
          linarith
        · have : (m : ℝ) / p ≤ (p - 1) / p := by gcongr
          have : ((p : ℝ) - 1) / p + 1 / (2 * p) < 1 := by
            rw [div_add_div _ _ hpR.ne' (by positivity), div_lt_one (by positivity)]; nlinarith
          nlinarith [Real.pi_pos]
      rw [abs_of_pos hpos]
  have hcore := leak_core n g p hg hp1 hgp u hu_abs
  calc ∑ j ∈ (range p).erase j', ‖muTildeJ μk p n k j v‖
      ≤ ∑ j ∈ (range p).erase j', B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) :=
        Finset.sum_le_sum hterm
    _ = B * ∑ m ∈ Icc 1 (p - 1), 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) := by
        rw [← Finset.mul_sum, hreindex]
    _ ≤ B * (Real.pi * U2 n g) := by gcongr
    _ = Real.pi * B * U2 n g := by ring

/-- Sidelobe bound of the Dirichlet kernel: for `1/n < t ≤ 1/4` and `n ≥ 21`,
`|sin(π n t)| ≤ (1/4) n sin(π t)`. -/
lemma sidelobe_pos (n : ℕ) (hn : 21 ≤ n) (t : ℝ) (h1 : 1 / (n : ℝ) < t) (h2 : t ≤ 1 / 4) :
    |Real.sin (Real.pi * n * t)| ≤ (1 / 4) * (n * Real.sin (Real.pi * t)) := by
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hnR : (21 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have ht0 : 0 < t := lt_trans (by positivity) h1
  set x := (n : ℝ) * t with hx
  have hx1 : 1 < x := by
    rw [hx]; rw [div_lt_iff₀ hnpos] at h1; linarith
  have hπx : Real.pi * n * t = Real.pi * x := by rw [hx]; ring
  rw [hπx]
  by_cases hx2 : 2 ≤ x
  · have hj : 2 / Real.pi * (Real.pi * t) ≤ Real.sin (Real.pi * t) :=
      Real.mul_le_sin (by positivity) (by nlinarith)
    rw [show 2 / Real.pi * (Real.pi * t) = 2 * t by field_simp] at hj
    have := Real.abs_sin_le_one (Real.pi * x)
    have : (n : ℝ) * (2 * t) ≤ n * Real.sin (Real.pi * t) := by gcongr
    nlinarith
  · push_neg at hx2
    set y := x - 1 with hy
    have hy0 : 0 < y := by linarith
    have hy1 : y < 1 := by linarith
    have hsx : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * y) := by
      rw [show Real.pi * x = Real.pi * y + ((1 : ℤ) : ℝ) * Real.pi by rw [hy]; push_cast; ring,
        abs_sin_add_int_mul_pi]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
    rw [hsx]
    -- lower bound on `n sin(π t)`
    have hπt : Real.pi * t < 2992 / 10000 := by
      have : t < 2 / n := by rw [lt_div_iff₀ hnpos]; linarith
      have : 2 / (n : ℝ) ≤ 2 / 21 := by gcongr
      nlinarith
    have hlow : (98 / 100) * (Real.pi * t) ≤ Real.sin (Real.pi * t) :=
      sin_ge_mul (Real.pi * t) _ (by positivity)
        (by have := mul_pos Real.pi_pos ht0; nlinarith)
    have hlow' : (98 / 100) * Real.pi * x ≤ n * Real.sin (Real.pi * t) := by
      have := mul_le_mul_of_nonneg_left hlow hnpos.le
      rw [hx]; nlinarith
    by_cases hy31 : y ≤ 31 / 100
    · have := Real.sin_le (show 0 ≤ Real.pi * y by positivity)
      nlinarith
    · push_neg at hy31
      have := Real.sin_le_one (Real.pi * y)
      nlinarith

lemma sidelobe (n : ℕ) (hn : 21 ≤ n) (θ : ℝ) (h1 : 1 / (n : ℝ) < |θ|) (h2 : |θ| ≤ 1 / 4) :
    |Real.sin (Real.pi * n * θ)| ≤ (1 / 4) * (n * |Real.sin (Real.pi * θ)|) := by
  rcases le_or_gt 0 θ with h | h
  · rw [abs_of_nonneg h] at h1 h2
    have := sidelobe_pos n hn θ h1 h2
    rw [abs_of_nonneg (a := Real.sin (Real.pi * θ)) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [Real.pi_pos]))]
    exact this
  · rw [abs_of_neg h] at h1 h2
    have := sidelobe_pos n hn (-θ) h1 h2
    rw [show Real.pi * n * θ = -(Real.pi * n * (-θ)) by ring, Real.sin_neg, abs_neg,
      show Real.pi * θ = -(Real.pi * (-θ)) by ring, Real.sin_neg, abs_neg,
      abs_of_nonneg (a := Real.sin (Real.pi * (-θ))) (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))]
    exact this

end PeriodicMAB.Upper.L7Aux

namespace PeriodicMAB.Upper.L7Aux

open PeriodicMAB.Upper.GridAux PeriodicMAB.Upper.LeakAux

lemma n_ge_21 (n g p : ℕ) (hA3 : Assumption3Arm n g p) (hp2 : 2 ≤ p) : 21 ≤ n := by
  have hgp := two_g_p_lt n g p hA3
  have hng : n ≤ g * g := by
    have h := hA3.2.1
    have h1 : (n : ℝ) ≤ (g : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg n)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    have : (n : ℝ) ≤ ((g * g : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h4g : 4 * g ≤ 2 * g * p := by nlinarith
  have hg5 : 5 ≤ g := by
    by_contra h
    push_neg at h
    have : g * g ≤ 4 * g := Nat.mul_le_mul_right g (by omega)
    omega
  omega

/-- The deterministic core of Lemma 7: if `|ε̃_k| < η` everywhere and
`2η + 2π U₂ B ≤ (3/4) b`, no maximizer of `|ỹ_k|` on `[j/p − g/n, j/p + g/n]` lies at distance
`> 1/n` from `j/p`. -/
lemma det_core {Ω : Type*} (μk : ℕ → ℝ) (ε : ℕ → Ω → ℝ) (p n g k : ℕ)
    (hper : IsMinPeriod μk p) (hA3 : Assumption3Arm n g p) (ω : Ω) (η : ℝ)
    (heps : ∀ w, ‖epsTilde ε n k w ω‖ < η)
    (hb : 2 * η + 2 * Real.pi * U2 n g * bigB μk p ≤ (3 / 4) * smallB μk p)
    (j' : ℕ) (hj' : j' ∈ presentSet μk p) (hj1 : 1 ≤ j') (v : ℝ)
    (hv : v ∈ Set.Icc ((j' : ℝ) / p - (g : ℝ) / n) ((j' : ℝ) / p + (g : ℝ) / n))
    (hmax : ∀ w ∈ Set.Icc ((j' : ℝ) / p - (g : ℝ) / n) ((j' : ℝ) / p + (g : ℝ) / n),
      ‖yTilde μk ε n k w ω‖ ≤ ‖yTilde μk ε n k v ω‖)
    (hfar : 1 / (n : ℝ) < |v - (j' : ℝ) / p|) : False := by
  have hp1 : 1 ≤ p := hper.1
  have hj'p : j' < p := Finset.mem_range.mp (Finset.mem_filter.mp hj').1
  have hp2 : 2 ≤ p := by omega
  have hg2 : 2 ≤ g := hA3.1
  have hgp := two_g_p_lt n g p hA3
  have hn21 := n_ge_21 n g p hA3 hp2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hgpR : 2 * (g : ℝ) * p < n := by exact_mod_cast hgp
  have hgn : (g : ℝ) / n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]; nlinarith
  have hgn0 : (0 : ℝ) ≤ (g : ℝ) / n := by positivity
  set B := bigB μk p
  set b' := fourierCoeff μk p j'
  -- decomposition of `ỹ`
  have hdec : ∀ w, yTilde μk ε n k w ω = muTildeJ μk p n k j' w +
      (∑ j ∈ (range p).erase j', muTildeJ μk p n k j w) + epsTilde ε n k w ω := by
    intro w
    rw [yTilde_eq, muTilde_eq_sum μk p n k hper,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj'p)]
  have hleak : ∀ w, |w - (j' : ℝ) / p| ≤ (g : ℝ) / n →
      ‖∑ j ∈ (range p).erase j', muTildeJ μk p n k j w‖ ≤ Real.pi * B * U2 n g :=
    fun w hw => (norm_sum_le _ _).trans (leak_erase μk p n g k (by omega) hp1 hgp j' hj'p w hw)
  -- lower bound at `j'/p`
  set w0 := (j' : ℝ) / p
  have hw0 : w0 ∈ Set.Icc ((j' : ℝ) / p - (g : ℝ) / n) ((j' : ℝ) / p + (g : ℝ) / n) :=
    ⟨by linarith, by linarith⟩
  have H0 := hmax w0 hw0
  have H1 : ‖b'‖ ≤ ‖yTilde μk ε n k w0 ω‖ + Real.pi * B * U2 n g + ‖epsTilde ε n k w0 ω‖ := by
    have hl := hleak w0 (by rw [sub_self, abs_zero]; exact hgn0)
    have e := hdec w0
    rw [muTildeJ_self μk p n k j' (by omega)] at e
    have : b' = yTilde μk ε n k w0 ω + (-(∑ j ∈ (range p).erase j', muTildeJ μk p n k j w0)) +
        (-epsTilde ε n k w0 ω) := by rw [e]; ring
    calc ‖b'‖ ≤ ‖yTilde μk ε n k w0 ω‖ + ‖-(∑ j ∈ (range p).erase j', muTildeJ μk p n k j w0)‖ +
          ‖-epsTilde ε n k w0 ω‖ := by rw [this]; exact norm_add₃_le
      _ ≤ _ := by rw [norm_neg, norm_neg]; linarith
  -- upper bound at `v`
  have hvj : |v - (j' : ℝ) / p| ≤ (g : ℝ) / n := by
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  have hside : ‖muTildeJ μk p n k j' v‖ ≤ ‖b'‖ / 4 := by
    set θ := (j' : ℝ) / p - v with hθ
    have hθa : |θ| = |v - (j' : ℝ) / p| := by rw [hθ, abs_sub_comm]
    have h1 : 1 / (n : ℝ) < |θ| := by rw [hθa]; exact hfar
    have h2 : |θ| ≤ 1 / 4 := by rw [hθa]; linarith
    have hsl := sidelobe n hn21 θ h1 h2
    have hmul := norm_muTildeJ_mul μk p n k j' v (by omega)
    rw [← hθ] at hmul
    have hθ0 : θ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h1; have : (0 : ℝ) < 1 / n := by positivity
      linarith
    have hsin : Real.sin (Real.pi * θ) ≠ 0 := by
      have hθ4 := abs_le.mp h2
      rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])]
      exact mul_ne_zero Real.pi_pos.ne' hθ0
    have hX : 0 < (n : ℝ) * |Real.sin (Real.pi * θ)| := mul_pos hnpos (abs_pos.mpr hsin)
    have hb0 := norm_nonneg b'
    have : ‖muTildeJ μk p n k j' v‖ * ((n : ℝ) * |Real.sin (Real.pi * θ)|) ≤
        ‖b'‖ / 4 * ((n : ℝ) * |Real.sin (Real.pi * θ)|) := by
      rw [hmul]; nlinarith
    exact le_of_mul_le_mul_right this hX
  have H2 : ‖yTilde μk ε n k v ω‖ ≤ ‖b'‖ / 4 + Real.pi * B * U2 n g + ‖epsTilde ε n k v ω‖ := by
    rw [hdec v]
    refine norm_add₃_le.trans ?_
    linarith [hleak v hvj]
  have hsb := smallB_le μk p j' hj'
  have e0 := heps w0
  have e1 := heps v
  nlinarith

/-- `n ε̄² (1 − π/24)² = 4 σ² H² log n`. -/
lemma n_epsBar_sq (σ H : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * epsBar σ H n ^ 2 * (1 - Real.pi / 24) ^ 2 = 4 * σ ^ 2 * H ^ 2 * Real.log n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (1 : ℝ) - Real.pi / 24 ≠ 0 := by
    have := Real.pi_lt_d2; intro h; linarith
  have hc' : (24 : ℝ) - Real.pi ≠ 0 := by
    have := Real.pi_lt_d2; intro h; linarith
  unfold epsBar
  rw [mul_pow, Real.sq_sqrt (div_nonneg hL hnpos.le)]
  field_simp
  ring

/-- **Lemma 7.** -/
theorem lemma7 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (hε : IsSubGaussianNoise P ε σ)
    (μk : ℕ → ℝ) (p n g k : ℕ) (H : ℝ) (hH : 0 < H)
    (hper : IsMinPeriod μk p) (hA3 : Assumption3Arm n g p)
    (hb : 2 * epsBar σ H n + 8 * Real.pi / 3 * U2 n g * bigB μk p ≤ smallB μk p) :
    P {ω | ∃ j ∈ presentSet μk p, 1 ≤ j ∧
        ∃ v ∈ Set.Icc ((j : ℝ) / p - (g : ℝ) / n) ((j : ℝ) / p + (g : ℝ) / n),
          (∀ w ∈ Set.Icc ((j : ℝ) / p - (g : ℝ) / n) ((j : ℝ) / p + (g : ℝ) / n),
            ‖yTilde μk ε n k w ω‖ ≤ ‖yTilde μk ε n k v ω‖) ∧
          1 / (n : ℝ) < |v - (j : ℝ) / p|} ≤
      ENNReal.ofReal (200 / (n : ℝ) ^ (0.867 * H ^ 2 - 1) +
        200 / (n : ℝ) ^ (0.6934 * H ^ 2 - 1)) := by
  by_cases hex : ∃ j ∈ presentSet μk p, 1 ≤ j
  swap
  · refine le_trans (measure_mono (t := (∅ : Set Ω)) ?_) (by rw [measure_empty]; exact zero_le)
    rintro ω ⟨j, hj, hj1, _⟩
    exact hex ⟨j, hj, hj1⟩
  obtain ⟨j0, hj0, hj01⟩ := hex
  have hp2 : 2 ≤ p := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hj0).1; omega
  have hn21 := n_ge_21 n g p hA3 hp2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  set L := Real.log n with hLd
  have hL : 0 < L := Real.log_pos hn1R
  have hσR : (0 : ℝ) < σ := hσ
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  set c := 1 - Real.pi / 24 with hcd
  have hc0 : 0 < c := by rw [hcd]; linarith
  have hc2 : c ^ 2 ≤ 7555 / 10000 := by
    have : c ≤ 8692 / 10000 := by rw [hcd]; linarith
    nlinarith
  set eb := epsBar σ H n with hebd
  have heb : 0 < eb := by
    rw [hebd]; unfold epsBar
    have : 0 < Real.sqrt (Real.log n / n) := Real.sqrt_pos.mpr (div_pos hL hnpos)
    have : 0 < 2 * (σ : ℝ) * H / (1 - Real.pi / 24) := by
      apply div_pos (by positivity); linarith
    positivity
  set δ := 3 / 4 * eb with hδd
  have hδ : 0 < δ := by positivity
  have hsub : {ω | ∃ j ∈ presentSet μk p, 1 ≤ j ∧
        ∃ v ∈ Set.Icc ((j : ℝ) / p - (g : ℝ) / n) ((j : ℝ) / p + (g : ℝ) / n),
          (∀ w ∈ Set.Icc ((j : ℝ) / p - (g : ℝ) / n) ((j : ℝ) / p + (g : ℝ) / n),
            ‖yTilde μk ε n k w ω‖ ≤ ‖yTilde μk ε n k v ω‖) ∧
          1 / (n : ℝ) < |v - (j : ℝ) / p|} ⊆ {ω | ∃ v : ℝ, δ ≤ ‖epsTilde ε n k v ω‖} := by
    rintro ω ⟨j, hj, hj1, v, hv, hmax, hfar⟩
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hcon
    exact det_core μk ε p n g k hper hA3 ω δ hcon (by rw [hδd]; linarith) j hj hj1 v hv hmax hfar
  refine (measure_mono hsub).trans ((epsTilde_sup_tail_grid P ε σ hσ hε n k (50 * n)
    (by omega) (by omega) δ hδ).trans (ENNReal.ofReal_le_ofReal ?_))
  have hcast : ((50 * n - n + 1 : ℕ) : ℝ) = 49 * n + 1 := by
    rw [show 50 * n - n + 1 = 49 * n + 1 by omega]; push_cast; ring
  rw [hcast]
  push_cast
  -- the exponent
  set a := 0.6934 * H ^ 2 with had
  have hZ := n_epsBar_sq σ H n (by omega)
  rw [← hebd, ← hcd, ← hLd] at hZ
  set Z := (n : ℝ) * eb ^ 2 with hZd
  have hZ0 : 0 ≤ Z := by positivity
  set Q := (σ : ℝ) ^ 2 * H ^ 2 * L with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hZQ : 4 * Q ≤ Z * (7555 / 10000) := by
    have := mul_le_mul_of_nonneg_left hc2 hZ0
    rw [hQd]; nlinarith
  have hkey : a * L ≤ n * δ ^ 2 * (49 * n + 1) / (4 * (σ : ℝ) ^ 2 * (50 * n)) := by
    rw [le_div_iff₀ (by positivity)]
    have e1 : (n : ℝ) * δ ^ 2 = 9 / 16 * Z := by rw [hδd, hZd]; ring
    have e2 : a * L * (4 * (σ : ℝ) ^ 2 * (50 * n)) = 200 * 0.6934 * Q * n := by
      rw [had, hQd]; ring
    rw [e2, show (n : ℝ) * δ ^ 2 * (49 * n + 1) = (n * δ ^ 2) * (49 * n + 1) by ring, e1]
    have : 4 * Q * n ≤ Z * (7555 / 10000) * n := mul_le_mul_of_nonneg_right hZQ hnpos.le
    nlinarith
  have hexp : Real.exp (-(n * δ ^ 2 * (49 * n + 1) / (4 * (σ : ℝ) ^ 2 * (50 * n)))) ≤
      Real.exp (-(a * L)) := Real.exp_le_exp.mpr (by linarith)
  have hpow : 200 / (n : ℝ) ^ (a - 1) = 200 * n * Real.exp (-(a * L)) := by
    rw [Real.rpow_def_of_pos hnpos, div_eq_iff (Real.exp_pos _).ne', mul_assoc, mul_assoc,
      ← Real.exp_add, show -(a * L) + Real.log n * (a - 1) = -L by rw [hLd]; ring,
      Real.exp_neg, hLd, Real.exp_log hnpos]
    field_simp
  have hfirst : 0 ≤ 200 / (n : ℝ) ^ (0.867 * H ^ 2 - 1) := by positivity
  rw [hpow]
  have : 4 * (50 * (n : ℝ)) * Real.exp (-(n * δ ^ 2 * (49 * n + 1) / (4 * (σ : ℝ) ^ 2 * (50 * n))))
      ≤ 200 * n * Real.exp (-(a * L)) := by
    rw [show 4 * (50 * (n : ℝ)) = 200 * n by ring]
    gcongr
  linarith

end PeriodicMAB.Upper.L7Aux

open PeriodicMAB.Upper

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (hε : IsSubGaussianNoise P ε σ)
    (μk : ℕ → ℝ) (p n g k : ℕ) (H : ℝ) (hH : 0 < H)
    (hper : IsMinPeriod μk p) (hA3 : Assumption3Arm n g p)
    (hb : 2 * epsBar σ H n + 8 * Real.pi / 3 * U2 n g * bigB μk p ≤ smallB μk p) :
    P {ω | ∃ j ∈ presentSet μk p, 1 ≤ j ∧
        ∃ v ∈ Set.Icc ((j : ℝ) / p - (g : ℝ) / n) ((j : ℝ) / p + (g : ℝ) / n),
          (∀ w ∈ Set.Icc ((j : ℝ) / p - (g : ℝ) / n) ((j : ℝ) / p + (g : ℝ) / n),
            ‖yTilde μk ε n k w ω‖ ≤ ‖yTilde μk ε n k v ω‖) ∧
          1 / (n : ℝ) < |v - (j : ℝ) / p|} ≤
      ENNReal.ofReal (200 / (n : ℝ) ^ (0.867 * H ^ 2 - 1) + 200 / (n : ℝ) ^ (0.6934 * H ^ 2 - 1)) :=
  PeriodicMAB.Upper.L7Aux.lemma7 P ε σ hσ hε μk p n g k H hH hper hA3 hb
