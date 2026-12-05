-- Prove2me | solution 1 for RelationalReciprocity.Dynamics.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:38:06.660231+00:00
-- url     : https://prove2.me/submissions/d28083bd-2850-4a8c-b343-d5668d4fcb43

import Mathlib
import Definitions.hex_01.hex_ad.Def_RelationalReciprocity_Dynamics_Model

open RelationalReciprocity.Dynamics

lemma rr3_gform (θ c v E : ℝ) (hE : E ^ 2 = θ + v ^ 2) (hs : 0 < E - v) :
    2 / 3 * (E ^ 3 - v ^ 3) - c * v ^ 2 =
      (-3 * c * (E - v) ^ 4 + 6 * c * (E - v) ^ 2 * θ - 3 * c * θ ^ 2 + 2 * (E - v) ^ 5
        + 6 * (E - v) * θ ^ 2) / (12 * (E - v) ^ 2) := by
  obtain ⟨s, hsd⟩ : ∃ s, s = E - v := ⟨_, rfl⟩
  rw [← hsd]
  rw [← hsd] at hs
  have hsne : s ≠ 0 := hs.ne'
  have hu : E + v = θ / s := by
    rw [eq_div_iff hsne, hsd]; nlinarith [hE]
  have hE2 : E = (s + θ / s) / 2 := by linarith
  have hv2 : v = (θ / s - s) / 2 := by linarith
  rw [hE2, hv2]
  field_simp
  ring

lemma rr3_case1 (θ c v E e : ℝ) (hθ : 0 < θ) (hc : 0 < c) (hcθ : c ^ 2 < θ) (hv : 0 ≤ v)
    (hE : E ^ 2 = θ + v ^ 2) (hs : 0 < E - v) (hE0 : 0 < E) (he : 0 ≤ e) :
    2 / 3 * (E ^ 3 - v ^ 3) - c * v ^ 2 - (e - E) ^ 2 * (e + 2 * E) / 3 ≤
        (3 * θ ^ 2 + 6 * c ^ 2 * θ - c ^ 4) / (12 * c) ∧
      ((3 * θ ^ 2 + 6 * c ^ 2 * θ - c ^ 4) / (12 * c) ≤
          2 / 3 * (E ^ 3 - v ^ 3) - c * v ^ 2 - (e - E) ^ 2 * (e + 2 * E) / 3 →
        e = (θ + c ^ 2) / (2 * c) ∧ v = (θ - c ^ 2) / (2 * c)) := by
  have gf := rr3_gform θ c v E hE hs
  obtain ⟨s, hsd⟩ : ∃ s, s = E - v := ⟨_, rfl⟩
  rw [← hsd] at gf hs
  have hsne : s ≠ 0 := hs.ne'
  have hcne : c ≠ 0 := hc.ne'
  have hθs : θ = s * (E + v) := by rw [hsd]; nlinarith [hE]
  have hs2 : s ^ 2 ≤ θ := by rw [hθs]; nlinarith
  set Q := 3 * θ ^ 2 - c ^ 2 * s ^ 2 - 2 * c * s ^ 3 with hQ
  have h1 : c ^ 2 * s ^ 2 < θ ^ 2 := by
    calc c ^ 2 * s ^ 2 ≤ c ^ 2 * θ := by gcongr
      _ < θ * θ := by gcongr
      _ = θ ^ 2 := by ring
  have hcs : c * s < θ := by
    have : (c * s) ^ 2 < θ ^ 2 := by rw [mul_pow]; exact h1
    exact (pow_lt_pow_iff_left₀ (by positivity) hθ.le (by norm_num)).1 this
  have h2 : c * s ^ 3 < θ ^ 2 := by
    calc c * s ^ 3 = (c * s) * s ^ 2 := by ring
      _ < θ * s ^ 2 := by gcongr
      _ ≤ θ * θ := by gcongr
      _ = θ ^ 2 := by ring
  have hQpos : 0 < Q := by rw [hQ]; nlinarith
  have key : 2 / 3 * (E ^ 3 - v ^ 3) - c * v ^ 2 =
      (3 * θ ^ 2 + 6 * c ^ 2 * θ - c ^ 4) / (12 * c) - (s - c) ^ 2 * Q / (12 * c * s ^ 2) := by
    rw [gf, hQ]; field_simp; ring
  have T1 : 0 ≤ (s - c) ^ 2 * Q / (12 * c * s ^ 2) := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) hQpos.le); positivity
  have hpos2 : 0 < e + 2 * E := by linarith
  have T2 : 0 ≤ (e - E) ^ 2 * (e + 2 * E) / 3 := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) hpos2.le); norm_num
  refine ⟨by rw [key]; linarith, fun h => ?_⟩
  rw [key] at h
  have e1 : (s - c) ^ 2 * Q / (12 * c * s ^ 2) = 0 := by linarith
  have e2 : (e - E) ^ 2 * (e + 2 * E) / 3 = 0 := by linarith
  have hsc : s = c := by
    rcases div_eq_zero_iff.1 e1 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · nlinarith [pow_eq_zero_iff (n := 2) (a := s - c) two_ne_zero |>.1 h]
      · exact absurd h hQpos.ne'
    · exfalso; have : 0 < 12 * c * s ^ 2 := by positivity
      linarith
  have heE : e = E := by
    have : (e - E) ^ 2 * (e + 2 * E) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · nlinarith [pow_eq_zero_iff (n := 2) (a := e - E) two_ne_zero |>.1 h]
    · linarith
  have hEv : E = v + c := by linarith
  have hv' : v = (θ - c ^ 2) / (2 * c) := by
    rw [eq_div_iff (by positivity)]; rw [hEv] at hE; linear_combination hE
  refine ⟨?_, hv'⟩
  rw [heE, hEv, hv']; field_simp; ring

lemma rr3_case2 (θ c r v E e : ℝ) (hr : 0 < r) (hrθ : r ^ 2 = θ) (hcr : r ≤ c) (hv : 0 ≤ v)
    (hE : E ^ 2 = θ + v ^ 2) (hs : 0 < E - v) (hE0 : 0 < E) (he : 0 ≤ e) :
    2 / 3 * (E ^ 3 - v ^ 3) - c * v ^ 2 - (e - E) ^ 2 * (e + 2 * E) / 3 ≤ 2 / 3 * r ^ 3 ∧
      (2 / 3 * r ^ 3 ≤ 2 / 3 * (E ^ 3 - v ^ 3) - c * v ^ 2 - (e - E) ^ 2 * (e + 2 * E) / 3 →
        e = r ∧ v = 0) := by
  have gf := rr3_gform θ c v E hE hs
  obtain ⟨s, hsd⟩ : ∃ s, s = E - v := ⟨_, rfl⟩
  rw [← hsd] at gf hs
  subst hrθ
  have hsne : s ≠ 0 := hs.ne'
  have hθs : r ^ 2 = s * (E + v) := by rw [hsd]; nlinarith [hE]
  have hs2 : s ^ 2 ≤ r ^ 2 := by rw [hθs]; nlinarith
  have hsr : s ≤ r := (pow_le_pow_iff_left₀ hs.le hr.le (by norm_num)).1 hs2
  set Q := 3 * c * (r + s) ^ 2 - 6 * r ^ 2 * s - 4 * r * s ^ 2 - 2 * s ^ 3 with hQ
  have hQlb : (r - s) * (3 * r ^ 2 + 3 * r * s + 2 * s ^ 2) ≤ Q := by
    rw [hQ]; nlinarith [mul_le_mul_of_nonneg_right hcr (sq_nonneg (r + s))]
  have hQ0 : 0 ≤ Q := le_trans (mul_nonneg (by linarith) (by positivity)) hQlb
  have key : 2 / 3 * (E ^ 3 - v ^ 3) - c * v ^ 2 =
      2 / 3 * r ^ 3 - (r - s) ^ 2 * Q / (12 * s ^ 2) := by
    rw [gf, hQ]; field_simp; ring
  have T1 : 0 ≤ (r - s) ^ 2 * Q / (12 * s ^ 2) := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) hQ0); positivity
  have hpos2 : 0 < e + 2 * E := by linarith
  have T2 : 0 ≤ (e - E) ^ 2 * (e + 2 * E) / 3 := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) hpos2.le); norm_num
  refine ⟨by rw [key]; linarith, fun h => ?_⟩
  rw [key] at h
  have e1 : (r - s) ^ 2 * Q / (12 * s ^ 2) = 0 := by linarith
  have e2 : (e - E) ^ 2 * (e + 2 * E) / 3 = 0 := by linarith
  have hsr' : s = r := by
    rcases div_eq_zero_iff.1 e1 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · nlinarith [pow_eq_zero_iff (n := 2) (a := r - s) two_ne_zero |>.1 h]
      · rw [h] at hQlb
        by_contra hne
        have : 0 < r - s := sub_pos.2 (lt_of_le_of_ne hsr hne)
        have : 0 < (r - s) * (3 * r ^ 2 + 3 * r * s + 2 * s ^ 2) := by positivity
        linarith
    · exfalso; have : 0 < 12 * s ^ 2 := by positivity
      linarith
  have heE : e = E := by
    have : (e - E) ^ 2 * (e + 2 * E) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · nlinarith [pow_eq_zero_iff (n := 2) (a := e - E) two_ne_zero |>.1 h]
    · linarith
  have hEv : E = v + r := by linarith
  have hv0 : v = 0 := by
    rw [hEv] at hE
    have h2 : v * (2 * r) = 0 := by linear_combination hE
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · linarith
  exact ⟨by linarith, hv0⟩

lemma rr3_decomp (P : RelationalReciprocity.Dynamics.Params) (hθ : 0 < P.θ) (hη : 0 < P.η)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ v E : ℝ, 0 ≤ v ∧ E ^ 2 = P.θ + v ^ 2 ∧ 0 < E - v ∧ 0 < E ∧
      v = Real.sqrt (P.η * w * P.θ) ∧ E = Real.sqrt (P.θ + v ^ 2) ∧
      w = 1 / (P.η * P.θ) * v ^ 2 ∧
      ∀ e : ℝ, profit P e w =
        2 / 3 * (E ^ 3 - v ^ 3) - 1 / (P.η * P.θ) * v ^ 2 - (e - E) ^ 2 * (e + 2 * E) / 3 := by
  have hk : 0 ≤ P.η * w * P.θ := by positivity
  set v := Real.sqrt (P.η * w * P.θ) with hvdef
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = P.η * w * P.θ := Real.sq_sqrt hk
  set E := Real.sqrt (P.θ + v ^ 2) with hEdef
  have hE2 : E ^ 2 = P.θ + v ^ 2 := Real.sq_sqrt (by positivity)
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hvE : v < E := by nlinarith
  have hwc : w = 1 / (P.η * P.θ) * v ^ 2 := by rw [hv2]; field_simp
  refine ⟨v, E, hv0, hE2, by linarith, by linarith, rfl, rfl, hwc, fun e => ?_⟩
  unfold profit bonus
  rw [← hvdef, ← hwc, ← hv2]
  linear_combination (-e) * hE2

theorem solution (P : RelationalReciprocity.Dynamics.Params) (hP : P.Standing) (hη : 0 < P.η) :
    0 < etabar P ∧
    (etabar P < P.η → ∀ e w : ℝ, IsFirstBest P e w ↔
      e = (1 + P.η ^ 2 * P.θ ^ 3) / (2 * P.η * P.θ) ∧
      w = (P.η ^ 2 * P.θ ^ 3 - 1) ^ 2 / (4 * P.η ^ 3 * P.θ ^ 3)) ∧
    (etabar P < P.η → 0 < (P.η ^ 2 * P.θ ^ 3 - 1) ^ 2 / (4 * P.η ^ 3 * P.θ ^ 3)) ∧
    (P.η ≤ etabar P → ∀ e w : ℝ, IsFirstBest P e w ↔ e = Real.sqrt P.θ ∧ w = 0) ∧
    (∀ K e w : ℝ, DESlack P K → (IsOptimal P K e w ↔ IsFirstBest P e w)) := by
  have hθ : 0 < P.θ := hP.1
  have hbar : etabar P < P.η ↔ 1 < P.η ^ 2 * P.θ ^ 3 := by
    unfold etabar
    rw [Real.sqrt_lt' hη, div_lt_iff₀ (by positivity)]
  -- generic: a bound attained at (e0, w0) with equality only there characterises first best
  have fb : ∀ G e0 w0 : ℝ, 0 ≤ e0 → 0 ≤ w0 → profit P e0 w0 = G →
      (∀ e w, 0 ≤ e → 0 ≤ w → profit P e w ≤ G ∧ (G ≤ profit P e w → e = e0 ∧ w = w0)) →
      ∀ e w, IsFirstBest P e w ↔ e = e0 ∧ w = w0 := by
    intro G e0 w0 he0 hw0 hG hb e w
    constructor
    · rintro ⟨he, hw, hmax⟩
      exact (hb e w he hw).2 (hG ▸ hmax e0 w0 he0 hw0)
    · rintro ⟨rfl, rfl⟩
      exact ⟨he0, hw0, fun e' w' h1 h2 => hG ▸ (hb e' w' h1 h2).1⟩
  set c := 1 / (P.η * P.θ) with hcdef
  have hc : 0 < c := by positivity
  have hcηθ : c * (P.η * P.θ) = 1 := by rw [hcdef]; field_simp
  -- case η > η̄
  have case1 : 1 < P.η ^ 2 * P.θ ^ 3 → ∀ e w : ℝ, IsFirstBest P e w ↔
      e = (1 + P.η ^ 2 * P.θ ^ 3) / (2 * P.η * P.θ) ∧
      w = (P.η ^ 2 * P.θ ^ 3 - 1) ^ 2 / (4 * P.η ^ 3 * P.θ ^ 3) := by
    intro h1
    have hcθ : c ^ 2 < P.θ := by
      have : c ^ 2 * (P.η ^ 2 * P.θ ^ 3) = P.θ := by
        rw [hcdef]; field_simp
      nlinarith
    have he0 : (1 + P.η ^ 2 * P.θ ^ 3) / (2 * P.η * P.θ) = (P.θ + c ^ 2) / (2 * c) := by
      rw [hcdef]; field_simp; ring
    set vs := (P.θ - c ^ 2) / (2 * c) with hvs
    have hvs0 : 0 ≤ vs := by rw [hvs]; apply div_nonneg <;> linarith
    have hw0 : (P.η ^ 2 * P.θ ^ 3 - 1) ^ 2 / (4 * P.η ^ 3 * P.θ ^ 3) = c * vs ^ 2 := by
      rw [hvs, hcdef]; field_simp; ring
    rw [he0, hw0]
    apply fb ((3 * P.θ ^ 2 + 6 * c ^ 2 * P.θ - c ^ 4) / (12 * c))
    · positivity
    · positivity
    · obtain ⟨v, E, hv, hE, hs, hE0, hvd, hEd, hwc, hp⟩ := rr3_decomp P hθ hη (c * vs ^ 2) (by positivity)
      have hvv : v = vs := by
        rw [hvd]
        have : P.η * (c * vs ^ 2) * P.θ = vs ^ 2 := by
          calc P.η * (c * vs ^ 2) * P.θ = (c * (P.η * P.θ)) * vs ^ 2 := by ring
            _ = vs ^ 2 := by rw [hcηθ, one_mul]
        rw [this, Real.sqrt_sq hvs0]
      have hEE : E = vs + c := by
        rw [hEd, hvv]
        have : P.θ + vs ^ 2 = (vs + c) ^ 2 := by rw [hvs]; field_simp; ring
        rw [this, Real.sqrt_sq (by positivity)]
      rw [hp, ← hcdef, hvv, hEE]
      have : (P.θ + c ^ 2) / (2 * c) = vs + c := by rw [hvs]; field_simp; ring
      rw [this, hvs]; field_simp; ring
    · intro e w he hw
      obtain ⟨v, E, hv, hE, hs, hE0, -, -, hwc, hp⟩ := rr3_decomp P hθ hη w hw
      rw [hp, ← hcdef]
      have := rr3_case1 P.θ c v E e hθ hc hcθ hv hE hs hE0 he
      refine ⟨this.1, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := this.2 h
      refine ⟨h1, ?_⟩
      rw [hwc, ← hcdef, h2]
  -- case η ≤ η̄
  have case2 : P.η ^ 2 * P.θ ^ 3 ≤ 1 → ∀ e w : ℝ, IsFirstBest P e w ↔
      e = Real.sqrt P.θ ∧ w = 0 := by
    intro h1
    set r := Real.sqrt P.θ with hrdef
    have hr : 0 < r := Real.sqrt_pos.2 hθ
    have hrθ : r ^ 2 = P.θ := Real.sq_sqrt hθ.le
    have hcr : r ≤ c := by
      have h2 : r ^ 2 ≤ c ^ 2 := by
        have : c ^ 2 * (P.η ^ 2 * P.θ ^ 3) = P.θ := by rw [hcdef]; field_simp
        nlinarith
      exact (pow_le_pow_iff_left₀ hr.le hc.le (by norm_num)).1 h2
    apply fb (2 / 3 * r ^ 3)
    · exact hr.le
    · exact le_refl 0
    · unfold profit bonus; simp; rw [← hrθ]; ring
    · intro e w he hw
      obtain ⟨v, E, hv, hE, hs, hE0, -, -, hwc, hp⟩ := rr3_decomp P hθ hη w hw
      rw [hp, ← hcdef]
      have := rr3_case2 P.θ c r v E e hr hrθ hcr hv hE hs hE0 he
      refine ⟨this.1, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := this.2 h
      refine ⟨h1, ?_⟩
      rw [hwc, h2]; ring
  have uniq : ∃ e0 w0 : ℝ, ∀ e w, IsFirstBest P e w ↔ e = e0 ∧ w = w0 := by
    by_cases h : 1 < P.η ^ 2 * P.θ ^ 3
    · exact ⟨_, _, case1 h⟩
    · exact ⟨_, _, case2 (not_lt.1 h)⟩
  refine ⟨Real.sqrt_pos.2 (by positivity), fun h => case1 (hbar.1 h), fun h => ?_,
    fun h => case2 (not_lt.1 (fun h' => (not_lt.2 h) (hbar.2 h'))), ?_⟩
  · have := hbar.1 h
    have : 0 < P.η ^ 2 * P.θ ^ 3 - 1 := by linarith
    positivity
  · rintro K e w ⟨e1, w1, hfb1, hb1⟩
    obtain ⟨e0, w0, hU⟩ := uniq
    constructor
    · rintro ⟨⟨he, hw, -⟩, hmax⟩
      have := hmax (e1, w1) ⟨hfb1.1, hfb1.2.1, hb1⟩
      exact ⟨he, hw, fun e' w' h1 h2 => (hfb1.2.2 e' w' h1 h2).trans this⟩
    · intro hfb
      obtain ⟨rfl, rfl⟩ := (hU e w).1 hfb
      obtain ⟨rfl, rfl⟩ := (hU e1 w1).1 hfb1
      exact ⟨⟨hfb.1, hfb.2.1, hb1⟩, fun x hx => hfb.2.2 x.1 x.2 hx.1 hx.2.1⟩
