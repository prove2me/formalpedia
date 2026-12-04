-- Prove2me | solution 1 for SpikyCVP.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:42:50.974203+00:00
-- url     : https://prove2.me/submissions/22db522f-9de0-4170-bc3c-cf12b376889e

import Mathlib
import Definitions.hex_87.hex_c4.Def_SpikyCVP_Jtau

open SpikyCVP

lemma spiky_convex_aux {r s K L U : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (h : ∀ x, L < x → x < U → 0 ≤ s * (r * ((r - 1) * x ^ (r - 1 - 1))) + K * 2) :
    ConvexOn ℝ (Set.Icc L U) (fun x => s * x ^ r + K * x ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc L U)
    (f' := fun x => s * (r * x ^ (r - 1)) + K * (2 * x))
    (f'' := fun x => s * (r * ((r - 1) * x ^ (r - 1 - 1))) + K * 2) ?_ ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := hL.trans hx.1
    apply ContinuousAt.continuousWithinAt
    have := Real.continuousAt_rpow_const x r (Or.inr hr.le)
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := (lt_of_le_of_lt hL hx.1).ne'
    apply HasDerivAt.hasDerivWithinAt
    have h1 := Real.hasDerivAt_rpow_const (p := r) (Or.inl hx0)
    have h2 := (hasDerivAt_pow 2 x)
    convert (h1.const_mul s).add (h2.const_mul K) using 1
    all_goals first | rfl | ring
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := (lt_of_le_of_lt hL hx.1).ne'
    apply HasDerivAt.hasDerivWithinAt
    have h1 := Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hx0)
    convert ((h1.const_mul r).const_mul s).add (((hasDerivAt_id x).const_mul 2).const_mul K) using 1
    all_goals first | rfl | ring
  · intro x hx
    rw [interior_Icc] at hx
    exact h x hx.1 hx.2

lemma spiky_sq_rpow {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num; congr 1; ring

lemma spiky_rpow_sub_two {z : ℝ} (hz : 0 < z) (p : ℝ) : z ^ (p - 2) * z ^ 2 = z ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hz]; norm_num

/-- Midpoint gap of `x ↦ x^p` on `[0, M]`. -/
lemma spiky_gap {p x y M : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxM : x ≤ M)
    (hyM : y ≤ M) (hM : 0 < M) :
    (p - 1) / 8 * M ^ (p - 2) * (x - y) ^ 2 ≤ (x ^ p + y ^ p) / 2 - ((x + y) / 2) ^ p := by
  set K := -((p - 1) * M ^ (p - 2) / 2) with hK
  have hconv : ConvexOn ℝ (Set.Icc 0 M) (fun t => 1 * t ^ p + K * t ^ 2) := by
    refine spiky_convex_aux le_rfl (by linarith) ?_
    intro t ht0 htM
    have h1 : M ^ (p - 2) ≤ t ^ (p - 1 - 1) := by
      rw [show p - 1 - 1 = p - 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos ht0 htM.le (by linarith)
    have h2 : 0 ≤ M ^ (p - 2) := Real.rpow_nonneg hM.le _
    have h3 : 0 ≤ t ^ (p - 1 - 1) := Real.rpow_nonneg ht0.le _
    rw [hK]
    nlinarith [mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 hp1.le)) h3]
  have := hconv.2 (show x ∈ Set.Icc 0 M from ⟨hx, hxM⟩) (show y ∈ Set.Icc 0 M from ⟨hy, hyM⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at this
  rw [hK] at this
  nlinarith

/-- `Jτ` near the diagonal: both arguments in `[M/2, M]`. -/
lemma spiky_near {τ p x y M : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 2) (hp1 : 1 < p) (hp2 : p < 2)
    (hxM : x ≤ M) (hyM : y ≤ M) (hM : 0 < M) (hx2 : M ≤ 2 * x) (hy2 : M ≤ 2 * y) :
    Jtau τ p x y ≤ 4 * τ * M ^ (p - 2) * (x - y) ^ 2 := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  set q := p / 2 with hq
  have hq0 : 0 ≤ q * (1 - q) := mul_nonneg (by rw [hq]; linarith) (by rw [hq]; linarith)
  set W := (M / 2) ^ (p - 4) with hW
  set K := q * (1 - q) * W / 2 with hK
  have hW0 : 0 ≤ W := Real.rpow_nonneg (by linarith) _
  have hconv : ConvexOn ℝ (Set.Icc ((M / 2) ^ 2) (M ^ 2)) (fun t => 1 * t ^ q + K * t ^ 2) := by
    refine spiky_convex_aux (by positivity) (by rw [hq]; linarith) ?_
    intro t ht0 _
    have h1 : t ^ (q - 1 - 1) ≤ W := by
      rw [hW, show p - 4 = 2 * (q - 1 - 1) by rw [hq]; ring, Real.rpow_mul (by linarith)]
      rw [show ((M / 2) ^ (2 : ℝ)) = (M / 2) ^ 2 by norm_cast]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) ht0.le (by rw [hq]; linarith)
    rw [hK]
    have h3 : 0 ≤ t ^ (q - 1 - 1) :=
      Real.rpow_nonneg ((by positivity : (0 : ℝ) ≤ (M / 2) ^ 2).trans ht0.le) _
    nlinarith [mul_le_mul_of_nonneg_left h1 hq0]
  have hA : x ^ 2 ∈ Set.Icc ((M / 2) ^ 2) (M ^ 2) := ⟨by nlinarith, by nlinarith⟩
  have hB : y ^ 2 ∈ Set.Icc ((M / 2) ^ 2) (M ^ 2) := ⟨by nlinarith, by nlinarith⟩
  have hc := hconv.2 hA hB (show 0 ≤ 1 - τ by linarith) hτ0.le (by ring)
  simp only [smul_eq_mul] at hc
  have hJ : Jtau τ p x y ≤ K * (τ * (1 - τ) * (x ^ 2 - y ^ 2) ^ 2) := by
    unfold Jtau
    rw [abs_of_nonneg hx, abs_of_nonneg hy, ← spiky_sq_rpow hx p, ← spiky_sq_rpow hy p]
    rw [← hq]
    linear_combination hc
  -- `K (x² − y²)² ≤ 4 M^{p−2} (x − y)²`
  have hWM : W * (M / 2) ^ 2 = (M / 2) ^ (p - 2) := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; norm_num; ring_nf
  have hM2 : (M / 2) ^ (p - 2) ≤ 2 * M ^ (p - 2) := by
    rw [Real.div_rpow hM.le (by norm_num)]
    have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ (p - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h2
    have h3 : 0 < (2 : ℝ) ^ (p - 2) := by positivity
    rw [div_le_iff₀ h3]
    have := Real.rpow_nonneg hM.le (p - 2)
    nlinarith
  have hq4 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hsum : (x + y) ^ 2 ≤ 16 * (M / 2) ^ 2 := by nlinarith
  have hd : (x ^ 2 - y ^ 2) ^ 2 = (x - y) ^ 2 * (x + y) ^ 2 := by ring
  have hKb : K * (x ^ 2 - y ^ 2) ^ 2 ≤ 4 * M ^ (p - 2) * (x - y) ^ 2 := by
    rw [hd, hK]
    have e1 : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    have e2 : W * (x + y) ^ 2 ≤ 16 * (M / 2) ^ (p - 2) := by rw [← hWM]; nlinarith
    have e4 : q * (1 - q) * (W * (x + y) ^ 2) ≤ 1 / 4 * (16 * (M / 2) ^ (p - 2)) := by
      apply mul_le_mul hq4 e2 (by positivity) (by norm_num)
    calc q * (1 - q) * W / 2 * ((x - y) ^ 2 * (x + y) ^ 2)
        = (x - y) ^ 2 * (q * (1 - q) * (W * (x + y) ^ 2)) / 2 := by ring
      _ ≤ (x - y) ^ 2 * (1 / 4 * (16 * (M / 2) ^ (p - 2))) / 2 := by gcongr
      _ ≤ (x - y) ^ 2 * (1 / 4 * (16 * (2 * M ^ (p - 2)))) / 2 := by gcongr
      _ = 4 * M ^ (p - 2) * (x - y) ^ 2 := by ring
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have : K * (τ * (1 - τ) * (x ^ 2 - y ^ 2) ^ 2) ≤ τ * (K * (x ^ 2 - y ^ 2) ^ 2) := by
    have : 0 ≤ K * (x ^ 2 - y ^ 2) ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hτ0.le hτ0.le) this]
  have := mul_le_mul_of_nonneg_left hKb hτ0.le
  linarith

/-- `Jτ ≤ τ^{p/2}(x^p + y^p)` for `x, y ≥ 0`. -/
lemma spiky_far {τ p x y : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 2) (hp1 : 1 < p) (hp2 : p < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Jtau τ p x y ≤ τ ^ (p / 2) * (x ^ p + y ^ p) := by
  unfold Jtau
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  have h1 := Real.rpow_add_le_add_rpow (p := p / 2) (a := (1 - τ) * x ^ 2) (b := τ * y ^ 2)
    (by nlinarith) (by positivity) (by linarith) (by linarith)
  have h2 : ((1 - τ) * x ^ 2) ^ (p / 2) ≤ x ^ p := by
    rw [← spiky_sq_rpow hx p]
    exact Real.rpow_le_rpow (by nlinarith) (by nlinarith) (by linarith)
  have h3 : (τ * y ^ 2) ^ (p / 2) = τ ^ (p / 2) * y ^ p := by
    rw [Real.mul_rpow hτ0.le (by positivity), spiky_sq_rpow hy p]
  have h4 : τ ≤ τ ^ (p / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hτ0 (by linarith) (show p / 2 ≤ 1 by linarith)
  have h5 : 0 ≤ x ^ p := Real.rpow_nonneg hx _
  have h6 : 0 ≤ y ^ p := Real.rpow_nonneg hy _
  nlinarith

lemma spiky_core {τ p x y : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 2) (hp1 : 1 < p) (hp2 : p < 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Jtau τ p x y ≤ 64 / (p - 1) * τ ^ (p / 2) * ((x ^ p + y ^ p) / 2 - ((x + y) / 2) ^ p) := by
  set M := max x y with hMdef
  have hxM : x ≤ M := le_max_left _ _
  have hyM : y ≤ M := le_max_right _ _
  rcases (le_max_left x y).trans' hx |>.eq_or_lt with hM0 | hM
  · have hx0 : x = 0 := le_antisymm (hM0 ▸ hxM) hx
    have hy0 : y = 0 := le_antisymm (hM0 ▸ hyM) hy
    subst hx0 hy0
    simp [Jtau, Real.zero_rpow (show p / 2 ≠ 0 by linarith), Real.zero_rpow (show p ≠ 0 by linarith)]
  have hG := spiky_gap hp1 hp2 hx hy hxM hyM hM
  have hτq : τ ≤ τ ^ (p / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hτ0 (by linarith) (show p / 2 ≤ 1 by linarith)
  have hMp : 0 ≤ M ^ (p - 2) := Real.rpow_nonneg hM.le _
  have hd : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have key : Jtau τ p x y ≤ 8 * τ ^ (p / 2) * M ^ (p - 2) * (x - y) ^ 2 := by
    have hcase : M ^ 2 ≤ 4 * (x - y) ^ 2 ∨ (M ≤ 2 * x ∧ M ≤ 2 * y) := by
      rcases le_total x y with h | h
      · rw [hMdef, max_eq_right h]
        by_cases h2 : y ≤ 2 * x
        · exact Or.inr ⟨h2, by linarith⟩
        · left; nlinarith
      · rw [hMdef, max_eq_left h]
        by_cases h2 : x ≤ 2 * y
        · exact Or.inr ⟨by linarith, h2⟩
        · left; nlinarith
    rcases hcase with hfar | ⟨hx2, hy2⟩
    · have h1 := spiky_far hτ0 hτ hp1 hp2 hx hy
      have hxp : x ^ p ≤ M ^ p := Real.rpow_le_rpow hx hxM (by linarith)
      have hyp : y ^ p ≤ M ^ p := Real.rpow_le_rpow hy hyM (by linarith)
      have h2 : M ^ p ≤ 4 * M ^ (p - 2) * (x - y) ^ 2 := by
        rw [← spiky_rpow_sub_two hM p]; nlinarith
      have hτp : 0 ≤ τ ^ (p / 2) := Real.rpow_nonneg hτ0.le _
      calc Jtau τ p x y ≤ τ ^ (p / 2) * (x ^ p + y ^ p) := h1
        _ ≤ τ ^ (p / 2) * (2 * (4 * M ^ (p - 2) * (x - y) ^ 2)) := by gcongr; linarith
        _ = 8 * τ ^ (p / 2) * M ^ (p - 2) * (x - y) ^ 2 := by ring
    · have h1 := spiky_near hτ0 hτ hp1 hp2 hxM hyM hM hx2 hy2
      have : 0 ≤ M ^ (p - 2) * (x - y) ^ 2 := mul_nonneg hMp hd
      nlinarith
  have hc : 0 ≤ 64 / (p - 1) * τ ^ (p / 2) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg hτ0.le _)
  calc Jtau τ p x y ≤ 8 * τ ^ (p / 2) * M ^ (p - 2) * (x - y) ^ 2 := key
    _ = 64 / (p - 1) * τ ^ (p / 2) * ((p - 1) / 8 * M ^ (p - 2) * (x - y) ^ 2) := by
        have hp0 : p - 1 ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG hc

theorem solution (τ p a b : ℝ) (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 2) (hp1 : 1 < p) (hp2 : p < 2) :
    SpikyCVP.Jtau τ p a b ≤
      64 / (p - 1) * τ ^ (p / 2) * ((|a| ^ p + |b| ^ p) / 2 - |(a + b) / 2| ^ p) := by
  have hJ : Jtau τ p a b = Jtau τ p |a| |b| := by simp [Jtau, sq_abs]
  have hab : |(a + b) / 2| ^ p ≤ ((|a| + |b|) / 2) ^ p := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (abs_add_le a b) (by norm_num)
  have hc : 0 ≤ 64 / (p - 1) * τ ^ (p / 2) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg hτ0.le _)
  rw [hJ]
  refine (spiky_core hτ0 hτ hp1 hp2 (abs_nonneg a) (abs_nonneg b)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hc
