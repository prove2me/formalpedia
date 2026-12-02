-- Prove2me | solution 1 for BBDisclosure.Total.equation_17_existence
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:20:39.61973+00:00
-- url     : https://prove2.me/submissions/79411b43-a984-45e9-8c47-70b8962e0dae
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game
import Theorems.hex_5d.hex_5d.Thm_BBDisclosure_Total_existB_selection
import Theorems.hex_3d.hex_be.Thm_BBDisclosure_Total_existB_devA
import Theorems.hex_e0.hex_f5.Thm_BBDisclosure_Total_existB_devB
import Theorems.hex_b0.hex_d4.Thm_BBDisclosure_Total_existB_corners

-- ===== Bel =====

open BBDisclosure.Stage2 MeasureTheory

namespace BBDLib

lemma bel_mem {h q : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    bel h q ∈ Set.Icc (0:ℝ) 1 := by
  unfold bel; split_ifs with hh
  · exact hq
  · constructor <;> linarith

lemma bel_mem' {h q : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hq : q ∈ Set.uIcc (0:ℝ) 1) :
    bel h q ∈ Set.Icc (0:ℝ) 1 := by
  rw [Set.uIcc_of_le zero_le_one] at hq; exact bel_mem h0 h1 hq

/-- integral of `g ∘ bel h` for continuous `g`. -/
lemma int_bel_comp {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ q in (0:ℝ)..1, g (bel h q) = h * g (h / 2) + ∫ q in h..1, g q := by
  have hiA : IntervalIntegrable (fun q => g (bel h q)) volume 0 h := by
    have : IntervalIntegrable (fun _ : ℝ => g (h/2)) volume 0 h := intervalIntegrable_const
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h0] at hq
    simp [bel, not_lt.2 hq.2]
  have hiB : IntervalIntegrable (fun q => g (bel h q)) volume h 1 := by
    have : IntervalIntegrable g volume h 1 := hg.intervalIntegrable _ _
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h1] at hq
    simp [bel, hq.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hiA hiB]
  have e1 : ∫ q in (0 : ℝ)..h, g (bel h q) = ∫ q in (0 : ℝ)..h, g (h / 2) :=
    intervalIntegral.integral_congr (fun q hq => by
      rw [Set.uIcc_of_le h0] at hq; simp [bel, not_lt.2 hq.2])
  have e2 : ∫ q in h..1, g (bel h q) = ∫ q in h..1, g q :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun q hq => by
      rw [Set.uIoc_of_le h1] at hq; simp [bel, hq.1]))
  rw [e1, e2, intervalIntegral.integral_const]
  simp

lemma intervalIntegrable_bel_comp {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g : ℝ → ℝ)
    (hg : Continuous g) : IntervalIntegrable (fun q => g (bel h q)) volume 0 1 := by
  have hiA : IntervalIntegrable (fun q => g (bel h q)) volume 0 h := by
    have : IntervalIntegrable (fun _ : ℝ => g (h/2)) volume 0 h := intervalIntegrable_const
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h0] at hq
    simp [bel, not_lt.2 hq.2]
  have hiB : IntervalIntegrable (fun q => g (bel h q)) volume h 1 := by
    have : IntervalIntegrable g volume h 1 := hg.intervalIntegrable _ _
    refine this.congr ?_
    intro q hq
    rw [Set.uIoc_of_le h1] at hq
    simp [bel, hq.1]
  exact hiA.trans hiB

/-- monotonicity of the belief expectation. -/
lemma int_bel_mono {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (g g' : ℝ → ℝ) (hg : Continuous g)
    (hg' : Continuous g') (hle : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≤ g' t) :
    ∫ q in (0:ℝ)..1, g (bel h q) ≤ ∫ q in (0:ℝ)..1, g' (bel h q) := by
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_bel_comp h0 h1 g hg) (intervalIntegrable_bel_comp h0 h1 g' hg')
  intro q hq
  exact hle _ (bel_mem h0 h1 hq)

lemma int_bel_id {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : ∫ q in (0:ℝ)..1, bel h q = 1 / 2 := by
  have := int_bel_comp h0 h1 (fun t => t) continuous_id
  rw [this, integral_id]; ring

lemma int_bel_affine {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (a b : ℝ) :
    ∫ q in (0:ℝ)..1, (a + b * bel h q) = a + b / 2 := by
  have := int_bel_comp h0 h1 (fun t => a + b * t) (by fun_prop)
  rw [this]
  have : ∫ (q : ℝ) in h..1, a + b * q = a * (1 - h) + b * ((1 - h^2)/2) := by
    rw [intervalIntegral.integral_add (f := fun _ => a) (g := fun q => b * q)
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp; ring
  rw [this]; ring

/-- the inner expectation as a function of the outer belief. -/
noncomputable def innerE (hb : ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  hb * f u (hb / 2) + ∫ t in hb..1, f u t

lemma innerE_cont (hb : ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    Continuous (innerE hb f) := by
  unfold innerE
  have h1 : Continuous fun u => f u (hb / 2) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun u => ∫ t in hb..1, f u t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf hb 1
  fun_prop

lemma int2_bel_eq {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) =
      ∫ qa in (0:ℝ)..1, innerE hb f (bel ha qa) := by
  apply intervalIntegral.integral_congr
  intro qa _
  exact int_bel_comp hb0 hb1 (f (bel ha qa)) (hf.comp (continuous_const.prodMk continuous_id))

lemma int2_bel_mono {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (f g : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, f u w ≤ g u w) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) ≤
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, g (bel ha qa) (bel hb qb) := by
  rw [int2_bel_eq ha0 ha1 hb0 hb1 f hf, int2_bel_eq ha0 ha1 hb0 hb1 g hg]
  apply int_bel_mono ha0 ha1 _ _ (innerE_cont hb f hf) (innerE_cont hb g hg)
  intro u hu
  have e1 := int_bel_comp hb0 hb1 (f u) (hf.comp (continuous_const.prodMk continuous_id))
  have e2 := int_bel_comp hb0 hb1 (g u) (hg.comp (continuous_const.prodMk continuous_id))
  unfold innerE
  rw [← e1, ← e2]
  exact int_bel_mono hb0 hb1 _ _ (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id)) (fun t ht => hle u hu t ht)

/-- expectation of an affine function of both beliefs. -/
lemma int2_bel_affine {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (a b d : ℝ) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, (a + b * bel ha qa + d * bel hb qb) =
      a + b / 2 + d / 2 := by
  have : ∀ qa, ∫ qb in (0:ℝ)..1, (a + b * bel ha qa + d * bel hb qb) =
      (a + d / 2) + b * bel ha qa := by
    intro qa; rw [int_bel_affine hb0 hb1]; ring
  simp_rw [this]; rw [int_bel_affine ha0 ha1]; ring

end BBDLib

-- ===== Turf =====

open BBDisclosure.Stage2

namespace BBDLib

noncomputable def po (L K : ℝ) : ℝ := max ((K + 2 * L) / 3) (K - 2 * L)
noncomputable def pn (L K : ℝ) : ℝ := max 0 ((4 * L - K) / 3)
noncomputable def ro (L K : ℝ) : ℝ := po L K * min L ((K + 2 * L) / 6)
noncomputable def rn (L K : ℝ) : ℝ := pn L K * max 0 ((4 * L - K) / 6)

lemma clamp_eq {L t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L) : min L (max 0 t) = t := by
  rw [max_eq_right h0, min_eq_right h1]

/-- Uniqueness of the Nash equilibrium of a turf price game. The incumbent charges `a`, the
poacher `b`; the incumbent's demand is `min L (max 0 ((K + b - a) / 2))` on a segment of length
`L`. If `0 ≤ K < 4L`, the only equilibrium in nonnegative prices is the interior one. -/
lemma turf_unique (K L a b : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) (hK : K < 4 * L) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = (K + 2 * L) / 3 ∧ b = (4 * L - K) / 3 := by
  set z := (K + b - a) / 2 with hz
  -- Case 1: z ≤ 0
  rcases le_or_gt z 0 with hz0 | hz0
  · exfalso
    have hD : min L (max 0 z) = 0 := by rw [max_eq_left hz0, min_eq_right hL.le]
    rcases lt_or_ge 0 (K + b) with hKb | hKb
    · have h := hA ((K + b) / 2) (by linarith)
      rw [hD, mul_zero] at h
      rcases le_total ((K + b - (K + b) / 2) / 2) L with h1 | h1
      · rw [clamp_eq (by linarith) h1] at h
        nlinarith
      · rw [max_eq_right (by linarith), min_eq_left h1] at h
        nlinarith
    · have hK0' : K = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have h := hB L hL.le
      rw [hD, hb0, zero_mul] at h
      have : min L (max 0 ((K + L - a) / 2)) ≤ L / 2 := by
        apply min_le_of_right_le
        apply max_le (by linarith)
        rw [hK0']; linarith
      nlinarith
  -- Case 2: z ≥ L
  rcases le_or_gt L z with hzL | hzL
  · exfalso
    have hD : min L (max 0 z) = L := by rw [max_eq_right (by linarith), min_eq_left hzL]
    rcases lt_or_ge 0 (a + 2 * L - K) with h2 | h2
    · have h := hB ((a + 2 * L - K) / 2) (by linarith)
      rw [hD, sub_self, mul_zero] at h
      have : min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2)) < L := by
        apply min_lt_of_right_lt
        apply max_lt hL
        linarith
      have : 0 < (a + 2 * L - K) / 2 * (L - min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2))) := by
        apply mul_pos (by linarith) (by linarith)
      linarith
    · -- a ≤ K - 2L; the incumbent gains by charging K/2
      have h := hA (K / 2) (by linarith)
      rw [hD] at h
      have hge : min L (K / 4) ≤ min L (max 0 ((K + b - K / 2) / 2)) := by
        apply min_le_min (le_refl _)
        apply le_max_of_le_right
        linarith
      have h3 : K / 2 * min L (K / 4) ≤ a * L := by
        have := mul_le_mul_of_nonneg_left hge (show 0 ≤ K / 2 by linarith)
        linarith
      rcases le_total L (K / 4) with h4 | h4
      · rw [min_eq_left h4] at h3
        nlinarith
      · rw [min_eq_right h4] at h3
        nlinarith [sq_nonneg (K - 4 * L)]
  -- Case 3: interior
  have hD : min L (max 0 z) = z := clamp_eq hz0.le hzL.le
  rw [hD] at hA hB
  set m := min z (L - z) with hm
  have hm0 : 0 < m := lt_min hz0 (by linarith)
  have hmz : m ≤ z := min_le_left _ _
  have hmL : m ≤ L - z := min_le_right _ _
  -- incumbent first-order condition
  have hFA : K + b - 2 * a = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(K + b - 2 * a))) / 4 with hd
      have e1 : min m (-(K + b - 2 * a)) ≤ m := min_le_left _ _
      have e2 : min m (-(K + b - 2 * a)) ≤ -(K + b - 2 * a) := min_le_right _ _
      have e3 : 0 < min m (-(K + b - 2 * a)) := lt_min hm0 (by linarith)
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(K + b - 2 * a) + d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (K + b - 2 * a)) / 4 with hd
      have e1 : min m (K + b - 2 * a) ≤ m := min_le_left _ _
      have e2 : min m (K + b - 2 * a) ≤ K + b - 2 * a := min_le_right _ _
      have e3 : 0 < min m (K + b - 2 * a) := lt_min hm0 hpos
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((K + b - 2 * a) - d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  -- poacher first-order condition
  have hFB : 2 * L - K + a - 2 * b = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(2 * L - K + a - 2 * b))) / 4 with hd
      have e1 : min m (-(2 * L - K + a - 2 * b)) ≤ m := min_le_left _ _
      have e2 : min m (-(2 * L - K + a - 2 * b)) ≤ -(2 * L - K + a - 2 * b) := min_le_right _ _
      have e3 : 0 < min m (-(2 * L - K + a - 2 * b)) := lt_min hm0 (by linarith)
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(2 * L - K + a - 2 * b) + d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (2 * L - K + a - 2 * b)) / 4 with hd
      have e1 : min m (2 * L - K + a - 2 * b) ≤ m := min_le_left _ _
      have e2 : min m (2 * L - K + a - 2 * b) ≤ 2 * L - K + a - 2 * b := min_le_right _ _
      have e3 : 0 < min m (2 * L - K + a - 2 * b) := lt_min hm0 hpos
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((2 * L - K + a - 2 * b) - d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  constructor <;> linarith

open BBDisclosure.Stage2


lemma turf_unique_corner (K L a b : ℝ) (hL : 0 < L) (hK : 4 * L ≤ K) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = K - 2 * L ∧ b = 0 := by
  set z := (K + b - a) / 2 with hz
  rcases le_or_gt z 0 with hz0 | hz0
  · exfalso
    have hD : min L (max 0 z) = 0 := by rw [max_eq_left hz0, min_eq_right hL.le]
    have h := hA ((K + b) / 2) (by linarith)
    rw [hD, mul_zero] at h
    rcases le_total ((K + b - (K + b) / 2) / 2) L with h1 | h1
    · rw [clamp_eq (by linarith) h1] at h
      nlinarith
    · rw [max_eq_right (by linarith), min_eq_left h1] at h
      nlinarith
  rcases le_or_gt L z with hzL | hzL
  · have hD : min L (max 0 z) = L := by rw [max_eq_right (by linarith), min_eq_left hzL]
    -- poacher: a ≤ K - 2L
    have haK : a ≤ K - 2 * L := by
      by_contra hcon
      push Not at hcon
      have h := hB ((a + 2 * L - K) / 2) (by linarith)
      rw [hD, sub_self, mul_zero] at h
      have : min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2)) < L := by
        apply min_lt_of_right_lt
        apply max_lt hL
        linarith
      have : 0 < (a + 2 * L - K) / 2 * (L - min L (max 0 ((K + (a + 2 * L - K) / 2 - a) / 2))) := by
        apply mul_pos (by linarith) (by linarith)
      linarith
    -- incumbent: a ≥ K + b - 2L
    have h := hA (K + b - 2 * L) (by linarith)
    rw [hD] at h
    rw [show (K + b - (K + b - 2 * L)) / 2 = L by ring, max_eq_right hL.le, min_self] at h
    have : K + b - 2 * L ≤ a := le_of_mul_le_mul_right h hL
    constructor <;> linarith
  -- interior
  have hD : min L (max 0 z) = z := clamp_eq hz0.le hzL.le
  rw [hD] at hA hB
  set m := min z (L - z) with hm
  have hm0 : 0 < m := lt_min hz0 (by linarith)
  have hmz : m ≤ z := min_le_left _ _
  have hmL : m ≤ L - z := min_le_right _ _
  have hFA : K + b - 2 * a = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(K + b - 2 * a))) / 4 with hd
      have e1 : min m (-(K + b - 2 * a)) ≤ m := min_le_left _ _
      have e2 : min m (-(K + b - 2 * a)) ≤ -(K + b - 2 * a) := min_le_right _ _
      have e3 : 0 < min m (-(K + b - 2 * a)) := lt_min hm0 (by linarith)
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(K + b - 2 * a) + d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (K + b - 2 * a)) / 4 with hd
      have e1 : min m (K + b - 2 * a) ≤ m := min_le_left _ _
      have e2 : min m (K + b - 2 * a) ≤ K + b - 2 * a := min_le_right _ _
      have e3 : 0 < min m (K + b - 2 * a) := lt_min hm0 hpos
      have h := hA (a + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((K + b - 2 * a) - d) := mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  have hFB : 2 * L - K + a - 2 * b = 0 := by
    by_contra hg
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · set d := -(min m (-(2 * L - K + a - 2 * b))) / 4 with hd
      have e1 : min m (-(2 * L - K + a - 2 * b)) ≤ m := min_le_left _ _
      have e2 : min m (-(2 * L - K + a - 2 * b)) ≤ -(2 * L - K + a - 2 * b) := min_le_right _ _
      have e3 : 0 < min m (-(2 * L - K + a - 2 * b)) := lt_min hm0 (by linarith)
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < (-d) * (-(2 * L - K + a - 2 * b) + d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
    · set d := (min m (2 * L - K + a - 2 * b)) / 4 with hd
      have e1 : min m (2 * L - K + a - 2 * b) ≤ m := min_le_left _ _
      have e2 : min m (2 * L - K + a - 2 * b) ≤ 2 * L - K + a - 2 * b := min_le_right _ _
      have e3 : 0 < min m (2 * L - K + a - 2 * b) := lt_min hm0 hpos
      have h := hB (b + d) (by rw [hd]; linarith)
      rw [clamp_eq (by rw [hd]; linarith) (by rw [hd]; linarith)] at h
      rw [hz] at h
      have : 0 < d * ((2 * L - K + a - 2 * b) - d) :=
        mul_pos (by rw [hd]; linarith) (by rw [hd]; linarith)
      nlinarith
  constructor <;> linarith

/-- Full characterization of the turf game's Nash equilibrium. -/
lemma turf_char (K L a b : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ a', 0 ≤ a' → a' * min L (max 0 ((K + b - a') / 2)) ≤
      a * min L (max 0 ((K + b - a) / 2)))
    (hB : ∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - a) / 2))) ≤
      b * (L - min L (max 0 ((K + b - a) / 2)))) :
    a = po L K ∧ b = pn L K := by
  unfold po pn
  rcases lt_or_ge K (4 * L) with hK | hK
  · obtain ⟨h1, h2⟩ := turf_unique K L a b hL hK0 hK ha hb hA hB
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := turf_unique_corner K L a b hL hK ha hb hA hB
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    exact ⟨h1, h2⟩

lemma po_nonneg {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) : 0 ≤ po L K :=
  le_max_of_le_left (by linarith)
lemma pn_nonneg (L K : ℝ) : 0 ≤ pn L K := le_max_left _ _

lemma demand_at (L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K) :
    min L (max 0 ((K + pn L K - po L K) / 2)) = min L ((K + 2 * L) / 6) := by
  unfold po pn
  rcases le_total K (4 * L) with h | h
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = (K + 2 * L) / 3 := max_eq_left (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = (4 * L - K) / 3 := max_eq_right (by linarith)
    rw [e1, e2]
    rw [show (K + (4 * L - K) / 3 - (K + 2 * L) / 3) / 2 = (K + 2 * L) / 6 by ring,
      max_eq_right (by linarith)]
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = K - 2 * L := max_eq_right (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = 0 := max_eq_left (by linarith)
    rw [e1, e2]
    rw [show (K + 0 - (K - 2 * L)) / 2 = L by ring, max_eq_right hL.le,
      min_eq_left (show L ≤ (K + 2 * L) / 6 by linarith), min_self]

/-- `(po, pn)` is a Nash equilibrium of the turf game. -/
lemma turf_ne (K L : ℝ) (hL : 0 < L) (hK0 : 0 ≤ K) :
    (∀ a', 0 ≤ a' → a' * min L (max 0 ((K + pn L K - a') / 2)) ≤
      po L K * min L (max 0 ((K + pn L K - po L K) / 2))) ∧
    (∀ b', 0 ≤ b' → b' * (L - min L (max 0 ((K + b' - po L K) / 2))) ≤
      pn L K * (L - min L (max 0 ((K + pn L K - po L K) / 2)))) := by
  rw [demand_at L K hL hK0]
  unfold po pn
  rcases le_total K (4 * L) with h | h
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = (K + 2 * L) / 3 := max_eq_left (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = (4 * L - K) / 3 := max_eq_right (by linarith)
    rw [e1, e2, min_eq_right (show (K + 2 * L) / 6 ≤ L by linarith)]
    constructor
    · intro a' ha'
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_right L (max 0 ((K + (4 * L - K) / 3 - a') / 2))) ha'
      have h3 : a' * max 0 ((K + (4 * L - K) / 3 - a') / 2) ≤
          (K + 2 * L) / 3 * ((K + 2 * L) / 6) := by
        rcases le_total ((K + (4 * L - K) / 3 - a') / 2) 0 with h3 | h3
        · rw [max_eq_left h3]; nlinarith
        · rw [max_eq_right h3]; nlinarith [sq_nonneg (a' - (K + 2 * L) / 3)]
      linarith
    · intro b' hb'
      have h1 : L - min L (max 0 ((K + b' - (K + 2 * L) / 3) / 2)) ≤
          max 0 (L - (K + b' - (K + 2 * L) / 3) / 2) := by
        rcases le_total L (max 0 ((K + b' - (K + 2 * L) / 3) / 2)) with h4 | h4
        · rw [min_eq_left h4]; simp
        · rw [min_eq_right h4]
          apply le_max_of_le_right
          have := le_max_right 0 ((K + b' - (K + 2 * L) / 3) / 2)
          linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hb'
      have h3 : b' * max 0 (L - (K + b' - (K + 2 * L) / 3) / 2) ≤
          (4 * L - K) / 3 * (L - (K + 2 * L) / 6) := by
        rcases le_total (L - (K + b' - (K + 2 * L) / 3) / 2) 0 with h3 | h3
        · rw [max_eq_left h3]; nlinarith
        · rw [max_eq_right h3]; nlinarith [sq_nonneg (b' - (4 * L - K) / 3)]
      linarith
  · have e1 : max ((K + 2 * L) / 3) (K - 2 * L) = K - 2 * L := max_eq_right (by linarith)
    have e2 : max 0 ((4 * L - K) / 3) = 0 := max_eq_left (by linarith)
    rw [e1, e2, min_eq_left (show L ≤ (K + 2 * L) / 6 by linarith)]
    constructor
    · intro a' ha'
      rcases le_total a' (K - 2 * L) with h3 | h3
      · have : a' * min L (max 0 ((K + 0 - a') / 2)) ≤ a' * L :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) ha'
        nlinarith
      · have h2 := mul_le_mul_of_nonneg_left
          (min_le_right L (max 0 ((K + 0 - a') / 2))) ha'
        have h5 : a' * max 0 ((K + 0 - a') / 2) ≤ (K - 2 * L) * L := by
          rcases le_total ((K + 0 - a') / 2) 0 with h4 | h4
          · rw [max_eq_left h4]; nlinarith
          · rw [max_eq_right h4]; nlinarith
        linarith
    · intro b' hb'
      rw [show (K + b' - (K - 2 * L)) / 2 = L + b' / 2 by ring, max_eq_right (by linarith),
        min_eq_left (by linarith)]
      simp

end BBDLib

-- ===== Model =====

open BBDisclosure.Stage2

namespace BBDLib

lemma xaTurf_eq (x1 a b u w : ℝ) :
    xaTurf x1 a b u w = min x1 (max 0 (((1 + u - w) + b - a) / 2)) := by
  unfold xaTurf; rw [show (1 + b - a + u - w) / 2 = ((1 + u - w) + b - a) / 2 by ring]

lemma one_sub_xbTurf (x1 a b u w : ℝ) (hx : x1 ≤ 1) :
    1 - xbTurf x1 a b u w = min (1 - x1) (max 0 (((1 + w - u) + a - b) / 2)) := by
  unfold xbTurf
  rw [show ((1 + w - u) + a - b) / 2 = 1 - (1 + b - a + u - w) / 2 by ring]
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma nashA_char (x1 u w : ℝ) (p : ℝ × ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w)
    (h : IsTurfNashA x1 u w p) : p = (po x1 (1 + u - w), pn x1 (1 + u - w)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := turf_char (1 + u - w) x1 p.1 p.2 hx hK0 h1 h2
    (fun a' ha' => by have := h3 a' ha'; simpa [revAturfA, xaTurf_eq] using this)
    (fun b' hb' => by have := h4 b' hb'; simpa [revBturfA, xaTurf_eq] using this)
  exact Prod.ext this.1 this.2

lemma nashB_char (x1 u w : ℝ) (p : ℝ × ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u)
    (h : IsTurfNashB x1 u w p) : p = (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  have := turf_char (1 + w - u) (1 - x1) p.2 p.1 (by linarith) hK0 h2 h1
    (fun a' ha' => by have := h4 a' ha'; simpa [revBturfB, one_sub_xbTurf _ _ _ _ _ hx.le] using this)
    (fun b' hb' => by
      have := h3 b' hb'; simpa [revAturfB, hy, one_sub_xbTurf _ _ _ _ _ hx.le] using this)
  exact Prod.ext this.2 this.1

lemma nashA_exists (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    IsTurfNashA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) := by
  obtain ⟨hA, hB⟩ := turf_ne (1 + u - w) x1 hx hK0
  refine ⟨po_nonneg hx.le hK0, pn_nonneg _ _, ?_, ?_⟩
  · intro a' ha'; have := hA a' ha'; simpa [revAturfA, xaTurf_eq] using this
  · intro b' hb'; have := hB b' hb'; simpa [revBturfA, xaTurf_eq] using this

lemma nashB_exists (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    IsTurfNashB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) := by
  obtain ⟨hA, hB⟩ := turf_ne (1 + w - u) (1 - x1) (by linarith) hK0
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  refine ⟨pn_nonneg _ _, po_nonneg (by linarith) hK0, ?_, ?_⟩
  · intro b' hb'; have := hB b' hb'
    simpa [revAturfB, hy, one_sub_xbTurf _ _ _ _ _ hx.le] using this
  · intro a' ha'; have := hA a' ha'
    simpa [revBturfB, one_sub_xbTurf _ _ _ _ _ hx.le] using this

lemma poacher_share (L K : ℝ) (hL : 0 < L) (hK : 0 ≤ K) :
    L - min L ((K + 2 * L) / 6) = max 0 ((4 * L - K) / 6) := by
  rcases le_total ((K + 2 * L) / 6) L with h | h
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring

lemma revAA_val (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    revAturfA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) = ro x1 (1 + u - w) := by
  unfold revAturfA ro; rw [xaTurf_eq]; simp only
  rw [demand_at _ _ hx hK0]

lemma revBA_val (x1 u w : ℝ) (hx : 0 < x1) (hK0 : 0 ≤ 1 + u - w) :
    revBturfA x1 u w (po x1 (1 + u - w), pn x1 (1 + u - w)) = rn x1 (1 + u - w) := by
  unfold revBturfA rn; rw [xaTurf_eq]; simp only
  rw [demand_at _ _ hx hK0, poacher_share _ _ hx hK0]

lemma revBB_val (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    revBturfB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) =
      ro (1 - x1) (1 + w - u) := by
  unfold revBturfB ro; rw [one_sub_xbTurf _ _ _ _ _ hx.le]; simp only
  rw [demand_at _ _ (by linarith) hK0]

lemma revAB_val (x1 u w : ℝ) (hx : x1 < 1) (hK0 : 0 ≤ 1 + w - u) :
    revAturfB x1 u w (pn (1 - x1) (1 + w - u), po (1 - x1) (1 + w - u)) =
      rn (1 - x1) (1 + w - u) := by
  have hy : ∀ a b : ℝ, xbTurf x1 a b u w - x1 = (1 - x1) - (1 - xbTurf x1 a b u w) := by
    intro a b; ring
  unfold revAturfB rn; rw [hy, one_sub_xbTurf _ _ _ _ _ hx.le]; simp only
  rw [demand_at _ _ (by linarith) hK0, poacher_share _ _ (by linarith) hK0]

end BBDLib

-- ===== Phi =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma po_cont : Continuous (fun p : ℝ × ℝ => po p.1 p.2) := by unfold po; fun_prop
lemma pn_cont : Continuous (fun p : ℝ × ℝ => pn p.1 p.2) := by unfold pn; fun_prop

lemma pn_ge (L K : ℝ) : (4 * L - K) / 3 ≤ pn L K := le_max_right _ _
lemma po_ge (L K : ℝ) : (K + 2 * L) / 3 ≤ po L K := le_max_left _ _
lemma pn_le {L K : ℝ} (hL : L ≤ 1 / 2) (hK : K ≤ 2) : pn L K ≤ (2 - K) / 3 :=
  max_le (by linarith) (by linarith)

/-- generic lower bound of a double belief-integral by an affine function. -/
lemma int2_ge {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hF : ∀ qa ∈ Set.uIcc (0:ℝ) 1, ∀ qb ∈ Set.uIcc (0:ℝ) 1, F qa qb = f (bel ha qa) (bel hb qb))
    (a b d : ℝ) (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, a + b * u + d * w ≤ f u w) :
    a + b / 2 + d / 2 ≤ ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb := by
  have e : ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb =
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) := by
    apply intervalIntegral.integral_congr; intro qa hqa
    apply intervalIntegral.integral_congr; intro qb hqb
    exact hF qa hqa qb hqb
  rw [e, ← int2_bel_affine ha0 ha1 hb0 hb1 a b d]
  exact int2_bel_mono ha0 ha1 hb0 hb1 (fun u w => a + b * u + d * w) f (by fun_prop) hf hle

lemma int2_le {ha hb : ℝ} (ha0 : 0 ≤ ha) (ha1 : ha ≤ 1) (hb0 : 0 ≤ hb) (hb1 : hb ≤ 1)
    (F : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hF : ∀ qa ∈ Set.uIcc (0:ℝ) 1, ∀ qb ∈ Set.uIcc (0:ℝ) 1, F qa qb = f (bel ha qa) (bel hb qb))
    (a b d : ℝ) (hle : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1, f u w ≤ a + b * u + d * w) :
    ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb ≤ a + b / 2 + d / 2 := by
  have e : ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, F qa qb =
      ∫ qa in (0:ℝ)..1, ∫ qb in (0:ℝ)..1, f (bel ha qa) (bel hb qb) := by
    apply intervalIntegral.integral_congr; intro qa hqa
    apply intervalIntegral.integral_congr; intro qb hqb
    exact hF qa hqa qb hqb
  rw [e, ← int2_bel_affine ha0 ha1 hb0 hb1 a b d]
  exact int2_bel_mono ha0 ha1 hb0 hb1 f (fun u w => a + b * u + d * w) hf (by fun_prop) hle

/-! Pointwise price identification under beliefs in [0,1]. -/

lemma σA_eq {x : ℝ} (hx : 0 < x) (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    σA u w = (po x (1 + u - w), pn x (1 + u - w)) :=
  nashA_char x u w _ hx (by linarith [hu.1, hw.2]) (hN u hu w hw)

lemma σB_eq {x : ℝ} (hx : x < 1) (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w))
    {u w : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    σB u w = (pn (1 - x) (1 + w - u), po (1 - x) (1 + w - u)) :=
  nashB_char x u w _ hx (by linarith [hu.2, hw.1]) (hN u hu w hw)

/-! The four expected-surplus terms (generic in the thresholds `h1` (about A) and `h2` (about B)). -/

section surplus
variable {x h1 h2 : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (h10 : 0 ≤ h1) (h11 : h1 ≤ 1)
  (h20 : 0 ≤ h2) (h21 : h2 ≤ 1)

include hx0 h10 h11 h20 h21 in
/-- `E(q̃_bn − p_bn) ≥ 1/6` when `x ≤ 1/2`. -/
lemma surBn_ge (hx : x ≤ 1 / 2) (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    1 / 6 ≤ ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2) := by
  have := int2_ge h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - pn x (1 + u - w)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-1 / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := pn_le (L := x) (K := 1 + u - w) hx (by linarith [hu.2, hw.1])
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
lemma surAn_le (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1) ≤ -1 / 2 + 4 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - pn (1 - x) (1 + w - u)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(3 - 4 * x) / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := pn_ge (1 - x) (1 + w - u)
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
lemma surBo_le (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σB (bel h1 qa) (bel h2 qb)).2) ≤ -1 / 2 + 2 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σB (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - po (1 - x) (1 + w - u)) (by
      have := po_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(3 - 2 * x) / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := po_ge (1 - x) (1 + w - u)
      linarith)
  linarith

include hx1 h10 h11 h20 h21 in
/-- `E(q̃_an − p_an) ≥ 1/6` when `x ≥ 1/2`. -/
lemma surAn_ge (hx : 1 / 2 ≤ x) (σB : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashB x u w (σB u w)) :
    1 / 6 ≤ ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1) := by
  have := int2_ge h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σB (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - pn (1 - x) (1 + w - u)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (1 - x, 1 + p.2 - p.1)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σB_eq hx1 σB hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-1 / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := pn_le (L := 1 - x) (K := 1 + w - u) (by linarith) (by linarith [hu.1, hw.2])
      linarith)
  linarith

include hx0 h10 h11 h20 h21 in
lemma surBn_le (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2) ≤ -1 / 2 + 4 * (1 - x) / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h2 qb - (σA (bel h1 qa) (bel h2 qb)).2)
    (fun u w => w - pn x (1 + u - w)) (by
      have := pn_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_snd.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(4 * x - 1) / 3) (1 / 3) (2 / 3) (fun u hu w hw => by
      have := pn_ge x (1 + u - w)
      linarith)
  linarith

include hx0 h10 h11 h20 h21 in
lemma surAo_le (σA : ℝ → ℝ → ℝ × ℝ)
    (hN : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, BBDisclosure.Stage2.IsTurfNashA x u w (σA u w)) :
    ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel h1 qa - (σA (bel h1 qa) (bel h2 qb)).1) ≤ 1 / 6 - 2 * x / 3 := by
  have := int2_le h10 h11 h20 h21 (fun qa qb => bel h1 qa - (σA (bel h1 qa) (bel h2 qb)).1)
    (fun u w => u - po x (1 + u - w)) (by
      have := po_cont.comp (show Continuous (fun p : ℝ × ℝ => (x, 1 + p.1 - p.2)) by fun_prop)
      exact continuous_fst.sub this)
    (fun qa hqa qb hqb => by
      show _ = _
      rw [σA_eq hx0 σA hN (bel_mem' h10 h11 hqa) (bel_mem' h20 h21 hqb)])
    (-(1 + 2 * x) / 3) (2 / 3) (1 / 3) (fun u hu w hw => by
      have := po_ge x (1 + u - w)
      linarith)
  linarith

end surplus

/-! Φ bounds for uniform disclosure. -/

lemma phiU_lower {c x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (e : ProfileU)
    (he : IsStage2EqU c x e) (pa1 pb1 : ℝ) :
    2 / 3 - 4 * x / 3 + pb1 - pa1 ≤ lhs6 e pa1 x - rhs6 e pb1 x := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, -⟩ := he
  have hx1 : x < 1 := by linarith
  have e1 := surBn_ge hx0 ha0 ha1 hb0 hb1 hx e.σA hNA
  have e2 := surAn_le hx1 ha0 ha1 hb0 hb1 e.σB hNB
  have e3 := surBo_le hx1 ha0 ha1 hb0 hb1 e.σB hNB
  unfold lhs6 rhs6 EsurBnU EsurAnU EsurBoU
  have m1 := le_max_left (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σA (bel e.qa qa) (bel e.qb qb)).2)) (-x + EsurAoU e)
  have m2 : max (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σB (bel e.qa qa) (bel e.qb qb)).1))
      (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σB (bel e.qa qa) (bel e.qb qb)).2)) ≤ -1 / 2 + x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

lemma phiU_upper {c x : ℝ} (hx1 : x < 1) (hx : 1 / 2 ≤ x) (e : ProfileU)
    (he : IsStage2EqU c x e) (pa1 pb1 : ℝ) :
    lhs6 e pa1 x - rhs6 e pb1 x ≤ 2 / 3 - 4 * x / 3 + pb1 - pa1 := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hNA, hNB, -⟩ := he
  have hx0 : 0 < x := by linarith
  have e1 := surAn_ge hx1 ha0 ha1 hb0 hb1 hx e.σB hNB
  have e2 := surBn_le hx0 ha0 ha1 hb0 hb1 e.σA hNA
  have e3 := surAo_le hx0 ha0 ha1 hb0 hb1 e.σA hNA
  unfold lhs6 rhs6 EsurBnU EsurAoU EsurAnU
  have m1 := le_max_left (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σB (bel e.qa qa) (bel e.qb qb)).1)) (-(1 - x) + EsurBoU e)
  have m2 : max (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qb qb - (e.σA (bel e.qa qa) (bel e.qb qb)).2))
      (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qa qa - (e.σA (bel e.qa qa) (bel e.qb qb)).1)) ≤ -1 / 6 - x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

/-! Φ bounds for BBD. -/

lemma phiB_lower {c x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (e : ProfileBBD)
    (he : IsStage2EqBBD c x e) (pa1 pb1 : ℝ) :
    2 / 3 - 4 * x / 3 + pb1 - pa1 ≤ lhs15 e pa1 x - rhs15 e pb1 x := by
  obtain ⟨⟨hao0, hao1⟩, ⟨han0, han1⟩, ⟨hbo0, hbo1⟩, ⟨hbn0, hbn1⟩, hNA, hNB, -⟩ := he
  have hx1 : x < 1 := by linarith
  have e1 := surBn_ge hx0 hao0 hao1 hbn0 hbn1 hx e.σA hNA
  have e2 := surAn_le hx1 han0 han1 hbo0 hbo1 e.σB hNB
  have e3 := surBo_le hx1 han0 han1 hbo0 hbo1 e.σB hNB
  unfold lhs15 rhs15 EsurBn EsurAn EsurBo
  have m1 := le_max_left (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbn qb - (e.σA (bel e.qao qa) (bel e.qbn qb)).2)) (-x + EsurAo e)
  have m2 : max (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qan qa - (e.σB (bel e.qan qa) (bel e.qbo qb)).1))
      (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbo qb - (e.σB (bel e.qan qa) (bel e.qbo qb)).2)) ≤ -1 / 2 + x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

lemma phiB_upper {c x : ℝ} (hx1 : x < 1) (hx : 1 / 2 ≤ x) (e : ProfileBBD)
    (he : IsStage2EqBBD c x e) (pa1 pb1 : ℝ) :
    lhs15 e pa1 x - rhs15 e pb1 x ≤ 2 / 3 - 4 * x / 3 + pb1 - pa1 := by
  obtain ⟨⟨hao0, hao1⟩, ⟨han0, han1⟩, ⟨hbo0, hbo1⟩, ⟨hbn0, hbn1⟩, hNA, hNB, -⟩ := he
  have hx0 : 0 < x := by linarith
  have e1 := surAn_ge hx1 han0 han1 hbo0 hbo1 hx e.σB hNB
  have e2 := surBn_le hx0 hao0 hao1 hbn0 hbn1 e.σA hNA
  have e3 := surAo_le hx0 hao0 hao1 hbn0 hbn1 e.σA hNA
  unfold lhs15 rhs15 EsurBn EsurAo EsurAn
  have m1 := le_max_left (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qan qa - (e.σB (bel e.qan qa) (bel e.qbo qb)).1)) (-(1 - x) + EsurBo e)
  have m2 : max (-(1 - x) + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qbn qb - (e.σA (bel e.qao qa) (bel e.qbn qb)).2))
      (-x + ∫ qa in (0 : ℝ)..1, ∫ qb in (0 : ℝ)..1,
      (bel e.qao qa - (e.σA (bel e.qao qa) (bel e.qbn qb)).1)) ≤ -1 / 6 - x / 3 :=
    max_le (by linarith) (by linarith)
  linarith

end BBDLib

-- ===== AsmU =====

open BBDisclosure.Stage2 BBDisclosure.Total MeasureTheory

namespace BBDLib

lemma lhs15_lin (e : ProfileBBD) (p x : ℝ) : lhs15 e p x = lhs15 e 0 x - p := by unfold lhs15; ring
lemma rhs15_lin (e : ProfileBBD) (p x : ℝ) : rhs15 e p x = rhs15 e 0 x - p := by unfold rhs15; ring

/-- intermediate values on `(0,1)`: with no root of `Ψ = d` and one point above `d`, `Ψ > d`. -/
lemma all_gt_of_no_root {Ψ : ℝ → ℝ} (hΨ : ContinuousOn Ψ (Set.Ioo 0 1)) {d : ℝ}
    (hno : ¬ ∃ x ∈ Set.Ioo (0:ℝ) 1, Ψ x = d) {x0 : ℝ} (hx0 : x0 ∈ Set.Ioo (0:ℝ) 1)
    (hd : d < Ψ x0) : ∀ x ∈ Set.Ioo (0:ℝ) 1, d < Ψ x := by
  intro x hx
  by_contra hle
  push Not at hle
  have := isPreconnected_Ioo.intermediate_value hx hx0 hΨ ⟨hle, hd.le⟩
  obtain ⟨y, hy, hyd⟩ := this
  exact hno ⟨y, hy, hyd⟩

theorem existB (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) : ∃ s : SPE_BBD, IsSymSPE_BBD c s := by
  obtain ⟨e, heq, hcont⟩ := existB_selection c hc0 hc
  set p : ℝ := (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) with hp
  set Ψ : ℝ → ℝ := fun x => lhs15 (e x) 0 x - rhs15 (e x) 0 x with hΨ
  have hcΨ : ContinuousOn Ψ (Set.Ioo 0 1) := hcont
  classical
  let sh : ℝ → ℝ → ℝ := fun pa pb =>
    if pa = pb then 1 / 2 else
    if h : ∃ x ∈ Set.Ioo (0:ℝ) 1, Ψ x = pa - pb then h.choose else
    if ∃ x ∈ Set.Ioo (0:ℝ) 1, pa - pb < Ψ x then 1 else 0
  have he' := heq (1 / 2) ⟨by norm_num, by norm_num⟩
  have he0 := heq 0 ⟨le_refl _, by norm_num⟩
  have he1 := heq 1 ⟨by norm_num, le_refl _⟩
  obtain ⟨cA1, cB1, cA0, cA2, cB0, cB2⟩ := existB_corners c hc0 hc (e 0) (e 1) (e (1 / 2)) he0 he1 he'
  have hp0 : 0 ≤ p := by
    have ha1 : 1 ≤ Real.sqrt (1 + 12 * c) := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1 + 12 * c by linarith), Real.sqrt_nonneg (1 + 12 * c)]
    have hd1 : 0 < Real.sqrt (1 + 108 * c) := Real.sqrt_pos.2 (by linarith)
    have t1 : c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) ≤ c * (5 + 54 * c) / 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have t2 : 0 ≤ c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c)) := by positivity
    rw [hp]; nlinarith
  -- Ψ at 1/2 vanishes
  have hΨhalf : Ψ (1 / 2) = 0 := by
    have h1 := phiB_lower (by norm_num) (le_refl _) (e (1/2)) he' 0 0
    have h2 := phiB_upper (by norm_num) (le_refl _) (e (1/2)) he' 0 0
    simp only [hΨ]; linarith
  refine ⟨⟨p, e, sh⟩, hp0, heq, ?_, ?_, ?_⟩
  · -- shares
    intro pa pb _ _
    show IsShareBBD e pa pb (sh pa pb)
    simp only [sh]
    split_ifs with h1 h2 h3
    · refine ⟨⟨by norm_num, by norm_num⟩, fun _ _ => ?_, fun h => by norm_num at h,
        fun h => by norm_num at h⟩
      rw [lhs15_lin, rhs15_lin]; have := hΨhalf; simp only [hΨ] at this; rw [h1]; linarith
    · obtain ⟨hm, hv⟩ := h2.choose_spec
      refine ⟨⟨hm.1.le, hm.2.le⟩, fun _ _ => ?_, fun h => absurd h (ne_of_gt hm.1),
        fun h => absurd h (ne_of_lt hm.2)⟩
      rw [lhs15_lin, rhs15_lin]; simp only [hΨ] at hv; linarith
    · obtain ⟨x0, hx0, hd⟩ := h3
      have hall := all_gt_of_no_root hcΨ h2 hx0 hd
      refine ⟨⟨by norm_num, le_refl _⟩, fun _ h => absurd h (lt_irrefl _),
        fun h => by norm_num at h, fun _ => ⟨1, by norm_num, fun x hx => ?_⟩⟩
      have := hall x ⟨by linarith [hx.1], hx.2⟩
      rw [lhs15_lin, rhs15_lin]; simp only [hΨ] at this; linarith
    · push Not at h3
      refine ⟨⟨le_refl _, by norm_num⟩, fun h => absurd h (lt_irrefl _),
        fun _ => ⟨1, by norm_num, fun x hx => ?_⟩, fun h => by norm_num at h⟩
      have := h3 x ⟨hx.1, by linarith [hx.2]⟩
      rw [lhs15_lin, rhs15_lin]; simp only [hΨ] at this; linarith
  · -- A's deviations
    intro pa hpa
    have hsym : sh p p = 1 / 2 := by simp [sh]
    show pa * sh pa p + exAnteA_BBD c (sh pa p) (e (sh pa p)) ≤
      p * sh p p + exAnteA_BBD c (sh p p) (e (sh p p))
    rw [hsym]
    by_cases h1 : pa = p
    · subst h1; rw [hsym]
    have hsh : sh pa p = (if h : ∃ x ∈ Set.Ioo (0:ℝ) 1, Ψ x = pa - p then h.choose else
        if ∃ x ∈ Set.Ioo (0:ℝ) 1, pa - p < Ψ x then 1 else 0) := by simp [sh, h1]
    rw [hsh]
    split_ifs with h2 h3
    · obtain ⟨hm, hv⟩ := h2.choose_spec
      have hpa' : pa = p + Ψ h2.choose := by linarith
      have := existB_devA c hc0 hc h2.choose hm.1 hm.2 (e h2.choose) (e (1/2))
        (heq _ ⟨hm.1.le, hm.2.le⟩) he' (by rw [← hp]; simp only [hΨ] at hpa'; linarith)
      rw [← hp] at this
      have hmul : pa * h2.choose = (p + Ψ h2.choose) * h2.choose := by rw [← hpa']
      simp only [hΨ] at hmul this
      linarith
    · obtain ⟨x0, hx0, hd⟩ := h3
      have hall := all_gt_of_no_root hcΨ h2 hx0 hd
      have hle : pa ≤ p - 1 := by
        by_contra hgt
        push Not at hgt
        set ε := pa - p + 1 with hε
        set y := 1 - min (ε / 8) (1 / 4) with hy
        have hm1 : min (ε / 8) (1 / 4) ≤ 1 / 4 := min_le_right _ _
        have hm2 : min (ε / 8) (1 / 4) ≤ ε / 8 := min_le_left _ _
        have hm3 : 0 < min (ε / 8) (1 / 4) := lt_min (by linarith) (by norm_num)
        have hyI : y ∈ Set.Ico (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h4 := cA1 y hyI (e y) (heq y ⟨by linarith [hyI.1], hyI.2.le⟩)
        have h5 := hall y ⟨by linarith [hyI.1], hyI.2⟩
        simp only [hΨ] at h5
        linarith
      exact cA2 pa hpa hle
    · simpa using cA0
  · -- B's deviations
    intro pb hpb
    have hsym : sh p p = 1 / 2 := by simp [sh]
    show pb * (1 - sh p pb) + exAnteB_BBD c (sh p pb) (e (sh p pb)) ≤
      p * (1 - sh p p) + exAnteB_BBD c (sh p p) (e (sh p p))
    rw [hsym]
    by_cases h1 : p = pb
    · subst h1; rw [hsym]
    have hsh : sh p pb = (if h : ∃ x ∈ Set.Ioo (0:ℝ) 1, Ψ x = p - pb then h.choose else
        if ∃ x ∈ Set.Ioo (0:ℝ) 1, p - pb < Ψ x then 1 else 0) := by simp [sh, h1]
    rw [hsh]
    split_ifs with h2 h3
    · obtain ⟨hm, hv⟩ := h2.choose_spec
      have hpb' : pb = p - Ψ h2.choose := by linarith
      have := existB_devB c hc0 hc h2.choose hm.1 hm.2 (e h2.choose) (e (1/2))
        (heq _ ⟨hm.1.le, hm.2.le⟩) he' (by rw [← hp]; simp only [hΨ] at hpb'; linarith)
      rw [← hp] at this
      have hmul : pb * (1 - h2.choose) = (p - Ψ h2.choose) * (1 - h2.choose) := by rw [← hpb']
      simp only [hΨ] at hmul this
      linarith
    · simpa using cB0
    · push Not at h3
      have hle : pb ≤ p - 1 := by
        by_contra hgt
        push Not at hgt
        set ε := pb - p + 1 with hε
        set y := min (ε / 8) (1 / 4) with hy
        have hm1 : y ≤ 1 / 4 := min_le_right _ _
        have hm2 : y ≤ ε / 8 := min_le_left _ _
        have hm3 : 0 < y := lt_min (by linarith) (by norm_num)
        have h4 := cB1 y ⟨hm3, hm1⟩ (e y) (heq y ⟨hm3.le, by linarith⟩)
        have h5 := h3 y ⟨hm3, by linarith⟩
        simp only [hΨ] at h5
        linarith
      exact cB2 pb hpb hle

end BBDLib


theorem solution (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) :
    ∃ s : BBDisclosure.Total.SPE_BBD, BBDisclosure.Total.IsSymSPE_BBD c s :=
  BBDLib.existB c hc0 hc
