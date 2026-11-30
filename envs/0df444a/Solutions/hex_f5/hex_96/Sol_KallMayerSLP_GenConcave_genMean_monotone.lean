-- Prove2me | solution 1 for KallMayerSLP.GenConcave.genMean_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:32:58.491056+00:00
-- url     : https://prove2.me/submissions/a9b7fc9d-ff08-4efb-9478-c118624ab583

import Mathlib
import Definitions.hex_39.hex_70.Def_KallMayerSLP_GenConcave_genMean

namespace KallMayerSLP.GenConcave.DMono

open Real

noncomputable def m (lam a b t : ℝ) : ℝ :=
  if t = 0 then a ^ lam * b ^ (1 - lam) else (lam * a ^ t + (1 - lam) * b ^ t) ^ (1 / t)

theorem rr {x : ℝ} (hx : 0 ≤ x) (p q : ℝ) : (x ^ p) ^ q = x ^ (p * q) := (rpow_mul hx p q).symm

theorem rinv {x t : ℝ} (hx : 0 ≤ x) (ht : t ≠ 0) : (x ^ t) ^ (1 / t) = x := by
  rw [rr hx, mul_one_div_cancel ht, rpow_one]

theorem wpos {lam x y : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < lam * x + (1 - lam) * y := by
  rcases hl0.lt_or_eq with h | h
  · have : 0 ≤ (1 - lam) * y := mul_nonneg (by linarith) hy.le
    nlinarith
  · subst h; simpa using hy

theorem jensen_lt {p x y lam : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y)
    (hl0 : 0 < lam) (hl1 : lam < 1) :
    (lam * x + (1 - lam) * y) ^ p < lam * x ^ p + (1 - lam) * y ^ p := by
  have := (strictConvexOn_rpow hp).2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) hxy hl0
    (by linarith : (0:ℝ) < 1 - lam) (by ring)
  simpa [smul_eq_mul] using this

theorem pow_ne {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hs : s ≠ 0) :
    a ^ s ≠ b ^ s := by
  intro h
  apply hab
  rw [← rinv ha.le hs, ← rinv hb.le hs, h]

theorem case_pos {s t lam a b : ℝ} (hs : 0 < s) (hst : s < t) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hl0 : 0 < lam) (hl1 : lam < 1) :
    (lam * a ^ s + (1 - lam) * b ^ s) ^ (1 / s) < (lam * a ^ t + (1 - lam) * b ^ t) ^ (1 / t) := by
  have ht : 0 < t := hs.trans hst
  have hp : 1 < t / s := by rw [lt_div_iff₀ hs]; linarith
  have J := jensen_lt hp (rpow_nonneg ha.le s) (rpow_nonneg hb.le s) (pow_ne ha hb hab hs.ne')
    hl0 hl1
  rw [rr ha.le, rr hb.le, show s * (t / s) = t by field_simp] at J
  have hS := wpos hl0.le hl1.le (rpow_pos_of_pos ha s) (rpow_pos_of_pos hb s)
  have J2 := rpow_lt_rpow (rpow_nonneg hS.le _) J (one_div_pos.2 ht)
  rw [rr hS.le, show t / s * (1 / t) = 1 / s by field_simp] at J2
  exact J2

theorem case_neg {s t lam a b : ℝ} (hst : s < t) (ht : t < 0) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hl0 : 0 < lam) (hl1 : lam < 1) :
    (lam * a ^ s + (1 - lam) * b ^ s) ^ (1 / s) < (lam * a ^ t + (1 - lam) * b ^ t) ^ (1 / t) := by
  have hs : s < 0 := hst.trans ht
  have hs0 := hs.ne
  have ht0 := ht.ne
  have hp : 1 < s / t := (one_lt_div_of_neg ht).2 hst
  have J := jensen_lt hp (rpow_nonneg ha.le t) (rpow_nonneg hb.le t) (pow_ne ha hb hab ht.ne)
    hl0 hl1
  rw [rr ha.le, rr hb.le, show t * (s / t) = s by field_simp] at J
  have hS := wpos hl0.le hl1.le (rpow_pos_of_pos ha t) (rpow_pos_of_pos hb t)
  have J2 := rpow_lt_rpow_of_neg (rpow_pos_of_pos hS _) J (one_div_neg.2 hs)
  rw [rr hS.le, show s / t * (1 / s) = 1 / t by field_simp] at J2
  exact J2

theorem geo_eq {a b t lam : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≠ 0) :
    ((a ^ t) ^ lam * (b ^ t) ^ (1 - lam)) ^ (1 / t) = a ^ lam * b ^ (1 - lam) := by
  rw [mul_rpow (rpow_nonneg (rpow_nonneg ha.le _) _) (rpow_nonneg (rpow_nonneg hb.le _) _),
    rr ha.le, rr ha.le, rr hb.le, rr hb.le]
  congr 2 <;> field_simp

theorem case_zero_pos {t lam a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hl0 : 0 < lam) (hl1 : lam < 1) :
    a ^ lam * b ^ (1 - lam) < (lam * a ^ t + (1 - lam) * b ^ t) ^ (1 / t) := by
  have G := (geom_mean_lt_arith_mean2_weighted_iff_of_pos hl0 (sub_pos.2 hl1)
    (rpow_nonneg ha.le t) (rpow_nonneg hb.le t) (by ring)).2 (pow_ne ha hb hab ht.ne')
  have G2 := rpow_lt_rpow (mul_nonneg (rpow_nonneg (rpow_nonneg ha.le _) _)
    (rpow_nonneg (rpow_nonneg hb.le _) _)) G (one_div_pos.2 ht)
  rwa [geo_eq ha hb ht.ne'] at G2

theorem case_neg_zero {s lam a b : ℝ} (hs : s < 0) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hl0 : 0 < lam) (hl1 : lam < 1) :
    (lam * a ^ s + (1 - lam) * b ^ s) ^ (1 / s) < a ^ lam * b ^ (1 - lam) := by
  have G := (geom_mean_lt_arith_mean2_weighted_iff_of_pos hl0 (sub_pos.2 hl1)
    (rpow_nonneg ha.le s) (rpow_nonneg hb.le s) (by ring)).2 (pow_ne ha hb hab hs.ne)
  have G2 := rpow_lt_rpow_of_neg (mul_pos (rpow_pos_of_pos (rpow_pos_of_pos ha _) _)
    (rpow_pos_of_pos (rpow_pos_of_pos hb _) _)) G (one_div_neg.2 hs)
  rwa [geo_eq ha hb hs.ne] at G2

theorem m_strict {s t lam a b : ℝ} (hst : s < t) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hl0 : 0 < lam) (hl1 : lam < 1) : m lam a b s < m lam a b t := by
  unfold m
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rcases lt_trichotomy t 0 with ht | ht | ht
    · rw [if_neg hs.ne, if_neg ht.ne]; exact case_neg hst ht ha hb hab hl0 hl1
    · rw [if_neg hs.ne, if_pos ht]; exact case_neg_zero hs ha hb hab hl0 hl1
    · rw [if_neg hs.ne, if_neg ht.ne']
      exact (case_neg_zero hs ha hb hab hl0 hl1).trans (case_zero_pos ht ha hb hab hl0 hl1)
  · subst hs; rw [if_pos rfl, if_neg hst.ne']; exact case_zero_pos hst ha hb hab hl0 hl1
  · rw [if_neg hs.ne', if_neg (hs.trans hst).ne']; exact case_pos hs hst ha hb hab hl0 hl1

theorem m_symm (lam a b t : ℝ) : m lam a b t = m (1 - lam) b a t := by
  unfold m
  split_ifs
  · rw [show 1 - (1 - lam) = lam by ring, mul_comm]
  · congr 1; ring

/-- for `a < b`, `a < m t < b`. -/
theorem m_between {t lam a b : ℝ} (ha : 0 < a) (hab : a < b) (hl0 : 0 < lam) (hl1 : lam < 1) :
    a < m lam a b t ∧ m lam a b t < b := by
  have hb : 0 < b := ha.trans hab
  unfold m
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [if_neg ht.ne]
    have h1 : b ^ t < a ^ t := rpow_lt_rpow_of_neg ha hab ht
    have hX : 0 < lam * a ^ t + (1 - lam) * b ^ t :=
      wpos hl0.le hl1.le (rpow_pos_of_pos ha t) (rpow_pos_of_pos hb t)
    have hl1' : 0 < 1 - lam := by linarith
    constructor
    · have := rpow_lt_rpow_of_neg hX (show lam * a ^ t + (1 - lam) * b ^ t < a ^ t by nlinarith)
        (one_div_neg.2 ht)
      rwa [rinv ha.le ht.ne] at this
    · have := rpow_lt_rpow_of_neg (rpow_pos_of_pos hb t)
        (show b ^ t < lam * a ^ t + (1 - lam) * b ^ t by nlinarith) (one_div_neg.2 ht)
      rwa [rinv hb.le ht.ne] at this
  · rw [if_pos ht]
    have e1 : a = a ^ lam * a ^ (1 - lam) := by
      rw [← rpow_add ha, show lam + (1 - lam) = 1 by ring, rpow_one]
    have e2 : b = b ^ lam * b ^ (1 - lam) := by
      rw [← rpow_add hb, show lam + (1 - lam) = 1 by ring, rpow_one]
    have h1 : a ^ (1 - lam) < b ^ (1 - lam) := rpow_lt_rpow ha.le hab (by linarith)
    have h2 : a ^ lam < b ^ lam := rpow_lt_rpow ha.le hab hl0
    have p1 := rpow_pos_of_pos ha lam
    have p2 := rpow_pos_of_pos hb (1 - lam)
    constructor
    · conv_lhs => rw [e1]
      exact mul_lt_mul_of_pos_left h1 p1
    · conv_rhs => rw [e2]
      exact mul_lt_mul_of_pos_right h2 p2
  · rw [if_neg ht.ne']
    have h1 : a ^ t < b ^ t := rpow_lt_rpow ha.le hab ht
    have hl1' : 0 < 1 - lam := by linarith
    constructor
    · have := rpow_lt_rpow (rpow_nonneg ha.le t)
        (show a ^ t < lam * a ^ t + (1 - lam) * b ^ t by nlinarith) (one_div_pos.2 ht)
      rwa [rinv ha.le ht.ne'] at this
    · have hX : 0 < lam * a ^ t + (1 - lam) * b ^ t :=
        wpos hl0.le hl1.le (rpow_pos_of_pos ha t) (rpow_pos_of_pos hb t)
      have := rpow_lt_rpow hX.le
        (show lam * a ^ t + (1 - lam) * b ^ t < b ^ t by nlinarith) (one_div_pos.2 ht)
      rwa [rinv hb.le ht.ne'] at this

theorem min_lt_m {t lam a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hl0 : 0 < lam)
    (hl1 : lam < 1) : min a b < m lam a b t ∧ m lam a b t < max a b := by
  rcases hab.lt_or_gt with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact m_between ha h hl0 hl1
  · rw [min_eq_right h.le, max_eq_left h.le, m_symm]
    exact m_between hb h (by linarith) (by linarith)

theorem m_deg {lam a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : lam = 0 ∨ lam = 1 ∨ a = b) (t : ℝ) :
    m lam a b t = if lam = 0 then b else a := by
  unfold m
  rcases h with rfl | rfl | rfl
  · rw [if_pos rfl]
    split_ifs with ht
    · simp
    · simp [rpow_rpow_inv hb.le ht]
  · rw [if_neg one_ne_zero]
    split_ifs with ht
    · simp
    · simp [rpow_rpow_inv ha.le ht]
  · rw [ite_self]
    split_ifs with ht
    · rw [← rpow_add ha, show lam + (1 - lam) = 1 by ring, rpow_one]
    · rw [show lam * a ^ t + (1 - lam) * a ^ t = a ^ t by ring, rinv ha.le ht]

theorem gm_bot {lam a b : ℝ} (hab : a * b ≠ 0) : genMean ⊥ lam a b = min a b := by
  unfold genMean; rw [if_neg hab, if_pos rfl]

theorem gm_top {lam a b : ℝ} (hab : a * b ≠ 0) : genMean ⊤ lam a b = max a b := by
  unfold genMean; rw [if_neg hab, if_neg top_ne_bot, if_pos rfl]

theorem gm_coe {lam a b x : ℝ} (hab : a * b ≠ 0) : genMean (x : EReal) lam a b = m lam a b x := by
  unfold genMean m
  rw [if_neg hab, if_neg (EReal.coe_ne_bot x), if_neg (EReal.coe_ne_top x), EReal.toReal_coe]

theorem strict_part : ∀ γ₁ γ₂ : EReal, γ₁ < γ₂ → ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ a b : ℝ,
    0 < a → 0 < b → a ≠ b → genMean γ₁ lam a b < genMean γ₂ lam a b := by
  intro γ₁ γ₂ h lam hlam a b ha hb hab
  have hab0 : a * b ≠ 0 := (mul_pos ha hb).ne'
  obtain ⟨hl0, hl1⟩ := hlam
  induction γ₁ using EReal.rec with
  | bot =>
    induction γ₂ using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe y => rw [gm_bot hab0, gm_coe hab0]; exact (min_lt_m ha hb hab hl0 hl1).1
    | top => rw [gm_bot hab0, gm_top hab0]; exact min_lt_max.2 hab
  | coe x =>
    induction γ₂ using EReal.rec with
    | bot => exact absurd h (not_lt_bot)
    | coe y =>
      rw [gm_coe hab0, gm_coe hab0]
      exact m_strict (EReal.coe_lt_coe_iff.1 h) ha hb hab hl0 hl1
    | top => rw [gm_coe hab0, gm_top hab0]; exact (min_lt_m ha hb hab hl0 hl1).2
  | top => exact absurd h not_top_lt

theorem weak_part : ∀ γ₁ γ₂ : EReal, γ₁ < γ₂ → ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℝ,
    0 ≤ a → 0 ≤ b → genMean γ₁ lam a b ≤ genMean γ₂ lam a b := by
  intro γ₁ γ₂ h lam hlam a b ha hb
  by_cases hab0 : a * b = 0
  · simp [genMean, hab0]
  have ha' : 0 < a := lt_of_le_of_ne ha (fun h' => hab0 (by rw [← h', zero_mul]))
  have hb' : 0 < b := lt_of_le_of_ne hb (fun h' => hab0 (by rw [← h', mul_zero]))
  obtain ⟨hl0, hl1⟩ := hlam
  by_cases hnd : 0 < lam ∧ lam < 1 ∧ a ≠ b
  · exact (strict_part γ₁ γ₂ h lam ⟨hnd.1, hnd.2.1⟩ a b ha' hb' hnd.2.2).le
  have hdeg : lam = 0 ∨ lam = 1 ∨ a = b := by
    by_contra hc
    push Not at hc
    exact hnd ⟨lt_of_le_of_ne hl0 (Ne.symm hc.1), lt_of_le_of_ne hl1 hc.2.1, hc.2.2⟩
  have hv1 : min a b ≤ (if lam = 0 then b else a) := by
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hv2 : (if lam = 0 then b else a) ≤ max a b := by
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  induction γ₁ using EReal.rec with
  | bot =>
    induction γ₂ using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe y => rw [gm_bot hab0, gm_coe hab0, m_deg ha' hb' hdeg]; exact hv1
    | top => rw [gm_bot hab0, gm_top hab0]; exact min_le_max
  | coe x =>
    induction γ₂ using EReal.rec with
    | bot => exact absurd h (not_lt_bot)
    | coe y => rw [gm_coe hab0, gm_coe hab0, m_deg ha' hb' hdeg, m_deg ha' hb' hdeg]
    | top => rw [gm_coe hab0, gm_top hab0, m_deg ha' hb' hdeg]; exact hv2
  | top => exact absurd h not_top_lt

end KallMayerSLP.GenConcave.DMono

open KallMayerSLP.GenConcave

theorem solution :
    (∀ γ₁ γ₂ : EReal, γ₁ < γ₂ → ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      genMean γ₁ lam a b ≤ genMean γ₂ lam a b) ∧
    (∀ γ₁ γ₂ : EReal, γ₁ < γ₂ → ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b →
      genMean γ₁ lam a b < genMean γ₂ lam a b) :=
  ⟨DMono.weak_part, DMono.strict_part⟩
