-- Prove2me | solution 1 for AdvanceSales.Pricing.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:40:58.690205+00:00
-- url     : https://prove2.me/submissions/cdb5ea98-cb19-486e-8e29-05b907a6d9fc

import Mathlib
import Definitions.hex_9b.hex_2c.Def_AdvanceSales_Pricing_Setting

open Real Set AdvanceSales.Pricing

namespace AdvSolB

lemma lam_exists (a : ℝ) (h1 : -exp (-1) ≤ a) (h2 : a ≤ 0) :
    ∃ w : ℝ, -1 ≤ w ∧ w * exp w = a := by
  have hc : ContinuousOn (fun w : ℝ => w * exp w) (Icc (-1) 0) :=
    (continuous_id.mul continuous_exp).continuousOn
  have hmem : a ∈ Icc ((fun w : ℝ => w * exp w) (-1)) ((fun w : ℝ => w * exp w) 0) := by
    simp only [neg_one_mul, zero_mul]
    exact ⟨h1, h2⟩
  obtain ⟨w, hw, hwa⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 0) hc hmem
  exact ⟨w, hw.1, hwa⟩

lemma Wk_spec (k : ℝ) (hk : 0 < k) : -1 ≤ Wk k ∧ Wk k < 0 := by
  set a := -(k + 1) * exp (-(k + 1)) with ha
  have hneg : a < 0 := by
    have := exp_pos (-(k + 1))
    rw [ha]; nlinarith
  have hlow : -exp (-1) ≤ a := by
    have h1 := add_one_le_exp k
    have h2 : exp k * exp (-(k + 1)) = exp (-1) := by rw [← exp_add]; ring_nf
    have h3 := exp_pos (-(k + 1))
    rw [ha, ← h2]
    nlinarith
  have hex : ∃ w : ℝ, -1 ≤ w ∧ w * exp w = a := lam_exists a hlow hneg.le
  have hspec : -1 ≤ Wk k ∧ Wk k * exp (Wk k) = a := by
    unfold Wk lambertW
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  refine ⟨hspec.1, ?_⟩
  by_contra hc
  push Not at hc
  have := mul_nonneg hc (exp_pos (Wk k)).le
  linarith [hspec.2]

lemma three_zero {g : ℝ → ℝ} {s : Set ℝ} (hg : StrictConvexOn ℝ s g) {x y z : ℝ}
    (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z)
    (h1 : g x = 0) (h2 : g y = 0) (h3 : g z = 0) : False := by
  have hzx : 0 < z - x := by linarith
  have ha : 0 < (z - y) / (z - x) := div_pos (by linarith) hzx
  have hb : 0 < (y - x) / (z - x) := div_pos (by linarith) hzx
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by
    field_simp; ring
  have key := hg.2 hx hz (ne_of_lt (hxy.trans hyz)) ha hb hab
  have hcomb : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hzx.ne']
    ring
  simp only [smul_eq_mul] at key
  rw [hcomb, h1, h3, h2] at key
  simp at key

end AdvSolB

open AdvSolB in
theorem solution (k : ℝ) (hk : 0 < k) :
    StrictConvexOn ℝ (Set.Ioi k) (f k) ∧
      ∃ w : ℝ, k + 1 < w ∧
        {v : ℝ | k < v ∧ f k v = 0} = {k + 1, w} := by
  obtain ⟨hc1, hc0⟩ := Wk_spec k hk
  set c := Wk k with hcdef
  have hf : ∀ v, f k v = (1 - v / (k + 1)) * c - log (v - k) := fun v => rfl
  -- strict convexity
  have hconv : StrictConvexOn ℝ (Ioi k) (f k) := by
    have hlog := (strictConcaveOn_log_Ioi.translate_right (-k)).neg
    have hpre : (fun z : ℝ => -k + z) ⁻¹' Ioi 0 = Ioi k := by
      ext z; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
    rw [hpre] at hlog
    have hlin : ConvexOn ℝ (Ioi k) (fun v : ℝ => (1 - v / (k + 1)) * c) := by
      refine ⟨convex_Ioi k, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
      simp only [smul_eq_mul]
      have hb : b = 1 - a := by linarith
      subst hb
      field_simp
      ring
    have := hlin.add_strictConvexOn hlog
    have e : f k = (fun v : ℝ => (1 - v / (k + 1)) * c) + -log ∘ fun z => -k + z := by
      funext v
      simp only [hf, Pi.add_apply, Pi.neg_apply, Function.comp]
      ring_nf
    rw [e]
    exact this
  refine ⟨hconv, ?_⟩
  have hk1 : 0 < k + 1 := by linarith
  have hzero1 : f k (k + 1) = 0 := by
    rw [hf]
    have : (k + 1) / (k + 1) = 1 := div_self hk1.ne'
    rw [this]; simp
  -- the slope s
  set s := -c / (k + 1) with hs
  have hs0 : 0 < s := div_pos (by linarith) hk1
  have hs1 : s < 1 := by
    rw [hs, div_lt_one hk1]; linarith
  have hft : ∀ t : ℝ, 0 < t → f k (k + 1 + t) = s * t - log (1 + t) := by
    intro t _
    rw [hf, hs]
    have : k + 1 + t - k = 1 + t := by ring
    rw [this]
    field_simp
    ring
  -- a negative value
  set t1 := (1 / s - 1) / 2 with ht1
  have h1s : 1 < 1 / s := by rw [lt_div_iff₀ hs0]; linarith
  have ht1pos : 0 < t1 := by rw [ht1]; linarith
  have hneg : f k (k + 1 + t1) < 0 := by
    rw [hft t1 ht1pos]
    have hlog := one_sub_inv_le_log_of_pos (show (0:ℝ) < 1 + t1 by linarith)
    have hinv : 1 - (1 + t1)⁻¹ = t1 / (1 + t1) := by field_simp; ring
    rw [hinv] at hlog
    have hlt : s * t1 < t1 / (1 + t1) := by
      rw [lt_div_iff₀ (by linarith)]
      have : s * (1 + t1) < 1 := by
        have h2 : 1 + t1 < 1 / s := by rw [ht1]; linarith
        calc s * (1 + t1) < s * (1 / s) := by gcongr
          _ = 1 := by field_simp
      nlinarith
    linarith
  -- a positive value
  set Y := 4 / s with hY
  have hY4 : 4 < Y := by rw [hY, lt_div_iff₀ hs0]; linarith
  set T := Y ^ 2 - 1 with hT
  have hTpos : 0 < T := by rw [hT]; nlinarith
  have hpos : 0 < f k (k + 1 + T) := by
    rw [hft T hTpos]
    have h1T : 1 + T = Y ^ 2 := by rw [hT]; ring
    rw [h1T, log_pow]
    have hlY := log_le_sub_one_of_pos (show (0:ℝ) < Y by linarith)
    have hsY : s * Y = 4 := by rw [hY]; field_simp
    have : s * (Y ^ 2 - 1) = 4 * Y - s := by
      have : s * Y ^ 2 = 4 * Y := by rw [pow_two, ← mul_assoc, hsY]
      rw [mul_sub, this, mul_one]
    rw [this]
    push_cast
    nlinarith
  have ht1T : t1 < T := by
    have h2 : t1 < 1 / s := by rw [ht1]; linarith
    have h3 : 1 / s < T := by
      rw [hT, hY]
      have : 1 / s < 4 / s := by gcongr; norm_num
      have h16 : 4 / s ≤ (4 / s) ^ 2 - 1 := by
        have : 4 < 4 / s := by rw [lt_div_iff₀ hs0]; linarith
        nlinarith
      linarith
    linarith
  -- IVT
  have hcont : ContinuousOn (f k) (Icc (k + 1 + t1) (k + 1 + T)) := by
    have : f k = fun v => (1 - v / (k + 1)) * c - log (v - k) := funext hf
    rw [this]
    apply ContinuousOn.sub
    · exact (by fun_prop : Continuous fun v : ℝ => (1 - v / (k + 1)) * c).continuousOn
    · apply ContinuousOn.log (by fun_prop)
      intro x hx
      have := hx.1
      linarith
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc (by linarith) hcont ⟨hneg.le, hpos.le⟩
  have hw1 : k + 1 < w := by linarith [hw.1]
  refine ⟨w, hw1, ?_⟩
  ext v
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hkv, hfv⟩
    by_contra hne
    push Not at hne
    obtain ⟨hne1, hne2⟩ := hne
    have hkw : w ∈ Ioi k := by simp only [mem_Ioi]; linarith
    have hkk : k + 1 ∈ Ioi k := by simp only [mem_Ioi]; linarith
    have hkv' : v ∈ Ioi k := hkv
    rcases lt_or_gt_of_ne hne1 with h | h
    · exact three_zero hconv hkv' hkw h hw1 hfv hzero1 hfw
    · rcases lt_or_gt_of_ne hne2 with h' | h'
      · exact three_zero hconv hkk hkw h h' hzero1 hfv hfw
      · exact three_zero hconv hkk hkv' hw1 h' hzero1 hfw hfv
  · rintro (rfl | rfl)
    · exact ⟨by linarith, hzero1⟩
    · exact ⟨by linarith, hfw⟩
