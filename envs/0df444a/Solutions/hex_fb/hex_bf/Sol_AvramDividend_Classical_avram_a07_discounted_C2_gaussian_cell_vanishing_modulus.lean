-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_discounted_C2_gaussian_cell_vanishing_modulus
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:31:00.918327+00:00
-- url     : https://prove2.me/submissions/7cd9813d-193e-4cd4-a00f-28a8e6962c78

import Theorems.hex_47.hex_0f.Thm_AvramDividend_Classical_avram_a07_local_C2_taylor_remainder_modulus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter AvramDividend.Classical
open scoped Topology
noncomputable section

theorem solution (v e : ℝ → ℝ) (a b l u T c σ : ℝ)
    (hal : a < l) (hub : u < b) (hT : 0 ≤ T)
    (hv : ContDiffOn ℝ 2 v (Ioo a b)) (he : ContDiff ℝ 2 e) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∀ z ∈ Icc l u, ∀ y ∈ Icc l u,
        t-s < δ → |y-z| < δ →
        |e t * v y - e s * v z -
          e s * deriv v z * (y-z-c*(t-s)) -
          e s * (iteratedDeriv 2 v z / 2) *
            ((y-z-c*(t-s))^2 - (t-s)*σ^2) -
          (e s * (c*deriv v z + σ^2/2 * iteratedDeriv 2 v z) +
            deriv e s * v z) * (t-s)| ≤ ε * ((t-s)+(y-z)^2) := by
  have hband : Icc l u ⊆ Ioo a b :=
    fun y hy => ⟨hal.trans_le hy.1, hy.2.trans_lt hub⟩
  have hc₂ : ContinuousOn (iteratedDeriv 2 v) (Ioo a b) := by
    have hWithin : ContinuousOn (iteratedDerivWithin 2 v (Ioo a b)) (Ioo a b) :=
      hv.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn
    apply hWithin.congr
    intro y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  have he₁ : Continuous (deriv e) := he.continuous_deriv (by norm_num)
  obtain ⟨Kv, hKv⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.continuousOn.mono hband)
  obtain ⟨Kv2, hKv2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc₂.mono hband)
  obtain ⟨Ke, hKe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.continuous.continuousOn : ContinuousOn e (Icc 0 T))
  obtain ⟨Ke1, hKe1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he₁.continuousOn : ContinuousOn (deriv e) (Icc 0 T))
  let K := 1 + |c| + |Kv| + |Kv2| + |Ke| + |Ke1|
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg c, abs_nonneg Kv, abs_nonneg Kv2, abs_nonneg Ke, abs_nonneg Ke1]
  have hK0 : 0 ≤ K := by linarith
  have hKv' (z : ℝ) (hz : z ∈ Icc l u) : |v z| ≤ K := by
    have h := hKv z hz
    rw [Real.norm_eq_abs] at h
    dsimp [K]
    linarith [le_abs_self Kv, abs_nonneg c, abs_nonneg Kv2, abs_nonneg Ke, abs_nonneg Ke1]
  have hKv2' (z : ℝ) (hz : z ∈ Icc l u) : |iteratedDeriv 2 v z| ≤ K := by
    have h := hKv2 z hz
    rw [Real.norm_eq_abs] at h
    dsimp [K]
    linarith [le_abs_self Kv2, abs_nonneg c, abs_nonneg Kv, abs_nonneg Ke, abs_nonneg Ke1]
  have hKe' (s : ℝ) (hs : s ∈ Icc 0 T) : |e s| ≤ K := by
    have h := hKe s hs
    rw [Real.norm_eq_abs] at h
    dsimp [K]
    linarith [le_abs_self Ke, abs_nonneg c, abs_nonneg Kv, abs_nonneg Kv2, abs_nonneg Ke1]
  have hKe1' (s : ℝ) (hs : s ∈ Icc 0 T) : |deriv e s| ≤ K := by
    have h := hKe1 s hs
    rw [Real.norm_eq_abs] at h
    dsimp [K]
    linarith [le_abs_self Ke1, abs_nonneg c, abs_nonneg Kv, abs_nonneg Kv2, abs_nonneg Ke]
  have hc : |c| ≤ K := by dsimp [K]; linarith [abs_nonneg Kv, abs_nonneg Kv2, abs_nonneg Ke, abs_nonneg Ke1]
  intro ε hε
  let M := 4 * (K+1)^4
  have hM : 0 < M := by dsimp [M]; positivity
  let η := ε / M
  have hη : 0 < η := div_pos hε hM
  have hηM : η*M = ε := div_mul_cancel₀ _ hM.ne'
  obtain ⟨δv, hδv, hmod⟩ :=
    avram_a07_local_C2_taylor_remainder_modulus v a b l u hal hub hv η hη
  obtain ⟨δe, hδe, hmodE⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (he₁.continuousOn : ContinuousOn (deriv e) (Icc 0 T))) η hη
  obtain ⟨δp, hδp, hmodP⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hv.continuousOn.mono hband)) η hη
  refine ⟨min η (min δv (min δe δp)), by positivity, ?_⟩
  intro s hs t ht hst z hz y hy hd hx
  let d := t-s
  let r := y-z
  have hd0 : 0 ≤ d := sub_nonneg.mpr hst
  have hdη : d ≤ η := hd.le.trans (min_le_left _ _)
  have hrη : |r| ≤ η := hx.le.trans (min_le_left _ _)
  have hcloseE : d < δe := hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcloseV : dist y z < δv := by
    rw [Real.dist_eq]
    exact hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcloseP : dist y z < δp := by
    rw [Real.dist_eq]
    exact hx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hSpatial : |v y - v z| ≤ η := by
    have h := hmodP y hy z hz hcloseP
    simpa [Real.dist_eq] using h.le
  have hTaylor : |v y - v z - deriv v z*r - iteratedDeriv 2 v z*r^2/2| ≤ η*r^2 :=
    hmod z hz y hy hcloseV
  have hDiscount : |e t-e s| ≤ K*d ∧
      |e t-e s-deriv e s*d| ≤ η*d := by
    by_cases h : s=t
    · subst t
      simp [d]
    · have hlt := lt_of_le_of_ne hst h
      obtain ⟨ξ,hξ,hder⟩ := exists_deriv_eq_slope e hlt
        he.continuous.continuousOn (he.differentiable (by norm_num)).differentiableOn
      have hξband : ξ ∈ Icc 0 T := ⟨hs.1.trans hξ.1.le,hξ.2.le.trans ht.2⟩
      have hξs : dist ξ s < δe := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ.1.le)]
        exact (sub_le_sub_right hξ.2.le s).trans_lt hcloseE
      have hosc : |deriv e ξ - deriv e s| ≤ η := by
        have hh := hmodE ξ hξband s hs hξs
        simpa [Real.dist_eq] using hh.le
      have heq : e t - e s = deriv e ξ * d := by
        dsimp [d]
        exact (eq_div_iff (sub_ne_zero.mpr (Ne.symm h))).mp hder |>.symm
      rw [heq]
      constructor
      · rw [abs_mul, abs_of_nonneg hd0]
        exact mul_le_mul_of_nonneg_right (hKe1' ξ hξband) hd0
      · rw [← sub_mul, abs_mul, abs_of_nonneg hd0]
        exact mul_le_mul_of_nonneg_right hosc hd0
  let A := (e t - e s - deriv e s*d)*v z
  let B := (e t-e s)*(v y-v z)
  let C := e s*(v y-v z-deriv v z*r-iteratedDeriv 2 v z*r^2/2)
  let F := e s*iteratedDeriv 2 v z*(c*d*r-c^2*d^2/2)
  have hA : |A| ≤ K*η*d := by
    dsimp [A]
    rw [abs_mul]
    calc
      _ ≤ (η*d)*K := mul_le_mul hDiscount.2 (hKv' z hz) (abs_nonneg _) (mul_nonneg hη.le hd0)
      _ = _ := by ring
  have hB : |B| ≤ K*η*d := by
    dsimp [B]
    rw [abs_mul]
    calc
      _ ≤ (K*d)*η := mul_le_mul hDiscount.1 hSpatial (abs_nonneg _) (mul_nonneg hK0 hd0)
      _ = _ := by ring
  have hC : |C| ≤ K*η*r^2 := by
    dsimp [C]
    rw [abs_mul]
    calc
      _ ≤ K*(η*r^2) := mul_le_mul (hKe' s hs) hTaylor (abs_nonneg _) hK0
      _ = _ := by ring
  have hFinner : |c*d*r-c^2*d^2/2| ≤ (K+K^2)*η*d := by
    have h1 : |c*d*r| ≤ K*d*η := by
      rw [abs_mul, abs_mul, abs_of_nonneg hd0]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc hd0) hrη (abs_nonneg _) (mul_nonneg hK0 hd0)
    have h2 : |c^2*d^2/2| ≤ K^2*d*η := by
      rw [abs_of_nonneg (by positivity : 0 ≤ c^2*d^2/2)]
      have hc2 : c^2 ≤ K^2 := by
        calc
          c^2 = |c|^2 := (sq_abs c).symm
          _ ≤ K^2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
      have hh := mul_le_mul hc2 (mul_le_mul_of_nonneg_left hdη hd0)
        (mul_nonneg hd0 hd0) (sq_nonneg K)
      calc
        c^2*d^2/2 ≤ c^2*d^2 := div_le_self (by positivity) (by norm_num)
        _ = c^2*(d*d) := by ring
        _ ≤ K^2*(d*η) := hh
        _ = _ := by ring
    calc
      _ ≤ |c*d*r| + |c^2*d^2/2| := by
        simpa [Real.norm_eq_abs] using norm_sub_le (c*d*r) (c^2*d^2/2)
      _ ≤ K*d*η + K^2*d*η := add_le_add h1 h2
      _ = _ := by ring
  have hF : |F| ≤ K^2*(K+K^2)*η*d := by
    dsimp [F]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (K*K)*((K+K^2)*η*d) := mul_le_mul
        (mul_le_mul (hKe' s hs) (hKv2' z hz) (abs_nonneg _) hK0)
        hFinner (abs_nonneg _) (mul_nonneg hK0 hK0)
      _ = _ := by ring
  have hM1 : 2*K + K^2*(K+K^2) ≤ M := by
    have hh : M - (2*K+K^2*(K+K^2)) =
        3*K^4+15*K^3+24*K^2+14*K+4 := by dsimp [M]; ring
    rw [← sub_nonneg,hh]
    positivity
  have hM2 : K ≤ M := by
    have hh : M-K = 4*K^4+16*K^3+24*K^2+15*K+4 := by dsimp [M]; ring
    rw [← sub_nonneg,hh]
    positivity
  have hsum : |A+B+C+F| ≤ ε*(d+r^2) := by
    calc
      _ ≤ |A|+|B|+|C|+|F| := by
        have h₁ := norm_add_le (A+B+C) F
        have h₂ := norm_add_le (A+B) C
        have h₃ := norm_add_le A B
        simp only [Real.norm_eq_abs] at h₁ h₂ h₃
        linarith
      _ ≤ K*η*d+K*η*d+K*η*r^2+K^2*(K+K^2)*η*d :=
        add_le_add (add_le_add (add_le_add hA hB) hC) hF
      _ = (2*K+K^2*(K+K^2))*η*d+K*η*r^2 := by ring
      _ ≤ M*η*d+M*η*r^2 := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM1 hη.le) hd0)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hη.le) (sq_nonneg r))
      _ = ε*(d+r^2) := by rw [mul_comm M η, hηM]; ring
  have hEq : e t * v y - e s * v z -
          e s * deriv v z * (y-z-c*(t-s)) -
          e s * (iteratedDeriv 2 v z / 2) *
            ((y-z-c*(t-s))^2 - (t-s)*σ^2) -
          (e s * (c*deriv v z + σ^2/2 * iteratedDeriv 2 v z) +
            deriv e s * v z) * (t-s) = A+B+C+F := by
    dsimp [A,B,C,F,d,r]
    ring
  rw [hEq]
  exact hsum
