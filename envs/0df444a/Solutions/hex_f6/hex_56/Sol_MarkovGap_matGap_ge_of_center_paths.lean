-- Prove2me | solution 1 for MarkovGap.matGap_ge_of_center_paths
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:24:47.018142+00:00
-- url     : https://prove2.me/submissions/e4c6b28b-1eeb-4877-a399-d8086f7529a4

import Mathlib
import Definitions.hex_39.hex_32.Def_DaviesMFHeis_Davies

open Matrix

namespace MGapAux

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma dirichlet (Lr : κ → κ → ℝ) (π : κ → ℝ) (hrow : ∀ i, ∑ j, Lr i j = 0)
    (hrev : ∀ i j, π i * Lr i j = π j * Lr j i) (f : κ → ℝ) :
    ∑ i, π i * f i * ∑ j, Lr i j * f j =
      -(1 / 2) * ∑ i, ∑ j, π i * Lr i j * (f i - f j) ^ 2 := by
  have h1 : ∀ i, ∑ j, Lr i j * f j = ∑ j, Lr i j * (f j - f i) := by
    intro i
    have : ∑ j, Lr i j * f i = 0 := by rw [← Finset.sum_mul, hrow i, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, this, sub_zero]
  have hL : ∑ i, π i * f i * ∑ j, Lr i j * f j =
      ∑ i, ∑ j, π i * Lr i j * (f i * (f j - f i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hswap : ∑ i, ∑ j, π i * Lr i j * (f j * (f i - f j)) =
      ∑ i, ∑ j, π i * Lr i j * (f i * (f j - f i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hrev b a]
  have hsq : ∀ i j, π i * Lr i j * (f i - f j) ^ 2 =
      -(π i * Lr i j * (f i * (f j - f i))) - π i * Lr i j * (f j * (f i - f j)) := by
    intros; ring
  simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hL, hswap]
  ring

lemma ker_const (Lr : κ → κ → ℝ) (π : κ → ℝ) (hrow : ∀ i, ∑ j, Lr i j = 0)
    (hrev : ∀ i j, π i * Lr i j = π j * Lr j i) (hoff : ∀ i j, i ≠ j → 0 ≤ Lr i j)
    (hpos : ∀ i, 0 < π i) (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < Lr a b) i j)
    (f : κ → ℝ) (hf : ∀ i, ∑ j, Lr i j * f j = 0) : ∀ i j, f i = f j := by
  have hD := dirichlet Lr π hrow hrev f
  simp only [hf, mul_zero, Finset.sum_const_zero] at hD
  have hnn : ∀ i j, 0 ≤ π i * Lr i j * (f i - f j) ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (mul_nonneg (hpos i).le (hoff i j hij)) (sq_nonneg _)
  have hsum0 : ∑ i, ∑ j, π i * Lr i j * (f i - f j) ^ 2 = 0 := by linarith
  have hterm : ∀ i j, π i * Lr i j * (f i - f j) ^ 2 = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => hnn i j)).1 hsum0 i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 h1 j (Finset.mem_univ _)
  have hedge : ∀ a b, 0 < Lr a b → f a = f b := by
    intro a b hab
    have := hterm a b
    have hp : π a * Lr a b ≠ 0 := (mul_pos (hpos a) hab).ne'
    have : (f a - f b) ^ 2 = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hp
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  intro i j
  induction hirr i j with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hedge _ _ hbc)


end MGapAux

namespace MGapAux2

variable {κ : Type} [Fintype κ]

/-- Poincaré identity for a mean-zero function. -/
lemma var_eq (π : κ → ℝ) (hsum : ∑ i, π i = 1) (f : κ → ℝ) (hf : ∑ i, π i * f i = 0) :
    ∑ i, π i * f i ^ 2 = (1 / 2) * ∑ x, ∑ y, π x * π y * (f x - f y) ^ 2 := by
  have e : ∀ x y, π x * π y * (f x - f y) ^ 2 =
      π y * (π x * f x ^ 2) + π x * (π y * f y ^ 2) - 2 * (π x * f x) * (π y * f y) := by
    intros; ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, hf]
  ring

/-- path bound. -/
lemma path_bound (W : κ → κ → ℝ) (f : κ → ℝ)
    (hT : ∀ a b, 0 ≤ W a b * (f a - f b) ^ 2)
    (w : ℝ) (hw : 0 < w) (D ℓ : ℕ) (hℓ : ℓ ≤ D) (η : ℕ → κ)
    (hstep : ∀ t < ℓ, w ≤ W (η t) (η (t + 1))) :
    w * (f (η 0) - f (η ℓ)) ^ 2 ≤ (D : ℝ) ^ 2 * ∑ a, ∑ b, W a b * (f a - f b) ^ 2 := by
  set T := ∑ a, ∑ b, W a b * (f a - f b) ^ 2
  have htel : f (η 0) - f (η ℓ) = ∑ t ∈ Finset.range ℓ, (f (η t) - f (η (t + 1))) := by
    rw [Finset.sum_range_sub' (fun t => f (η t))]
  have hcs : (∑ t ∈ Finset.range ℓ, (f (η t) - f (η (t + 1)))) ^ 2 ≤
      (ℓ : ℝ) * ∑ t ∈ Finset.range ℓ, (f (η t) - f (η (t + 1))) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range ℓ) (f := fun t => f (η t) - f (η (t + 1)))
    simpa using this
  have hterm : ∀ t ∈ Finset.range ℓ, w * (f (η t) - f (η (t + 1))) ^ 2 ≤ T := by
    intro t ht
    have h1 : w * (f (η t) - f (η (t + 1))) ^ 2 ≤
        W (η t) (η (t + 1)) * (f (η t) - f (η (t + 1))) ^ 2 :=
      mul_le_mul_of_nonneg_right (hstep t (Finset.mem_range.1 ht)) (sq_nonneg _)
    refine h1.trans ?_
    have h2 : W (η t) (η (t + 1)) * (f (η t) - f (η (t + 1))) ^ 2 ≤
        ∑ b, W (η t) b * (f (η t) - f b) ^ 2 :=
      Finset.single_le_sum (f := fun b => W (η t) b * (f (η t) - f b) ^ 2)
        (fun b _ => hT _ b) (Finset.mem_univ _)
    refine h2.trans ?_
    exact Finset.single_le_sum (f := fun a => ∑ b, W a b * (f a - f b) ^ 2)
      (fun a _ => Finset.sum_nonneg fun b _ => hT a b) (Finset.mem_univ _)
  have hsumT : w * ∑ t ∈ Finset.range ℓ, (f (η t) - f (η (t + 1))) ^ 2 ≤ ℓ * T := by
    rw [Finset.mul_sum]
    have := Finset.sum_le_sum hterm
    simpa using this
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hT a b
  have hℓD : (ℓ : ℝ) ≤ D := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  rw [htel]
  calc w * (∑ t ∈ Finset.range ℓ, (f (η t) - f (η (t + 1)))) ^ 2
      ≤ w * ((ℓ : ℝ) * ∑ t ∈ Finset.range ℓ, (f (η t) - f (η (t + 1))) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hw.le
    _ = (ℓ : ℝ) * (w * ∑ t ∈ Finset.range ℓ, (f (η t) - f (η (t + 1))) ^ 2) := by ring
    _ ≤ (ℓ : ℝ) * (ℓ * T) := mul_le_mul_of_nonneg_left hsumT hℓ0
    _ ≤ (D : ℝ) ^ 2 * T := by nlinarith [mul_le_mul hℓD hℓD hℓ0 (by linarith)]

/-- shifted variance bound for mean-zero f. -/
lemma var_le_shift (π : κ → ℝ) (hsum : ∑ i, π i = 1) (f : κ → ℝ) (hf : ∑ i, π i * f i = 0)
    (c : ℝ) : ∑ i, π i * f i ^ 2 ≤ ∑ i, π i * (f i - c) ^ 2 := by
  have e : ∀ i, π i * (f i - c) ^ 2 = π i * f i ^ 2 - 2 * c * (π i * f i) + c ^ 2 * π i := by
    intro i; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, hsum]
  nlinarith [sq_nonneg c]

end MGapAux2

open MGapAux MGapAux2 in
theorem solution {κ : Type} [Fintype κ] [DecidableEq κ]
    (L : Matrix κ κ ℂ) (π : κ → ℝ)
    (hreal : ∀ i j, (L i j).im = 0)
    (hoff : ∀ i j, i ≠ j → 0 ≤ (L i j).re)
    (hrow : ∀ i, ∑ j, L i j = 0)
    (hpos : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1)
    (hrev : ∀ i j, π i * (L i j).re = π j * (L j i).re)
    (m : κ) (D : ℕ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r)
    (hpath : ∀ x, ∃ ℓ ≤ D, ∃ η : ℕ → κ, η 0 = x ∧ η ℓ = m ∧
      ∀ t < ℓ, π x ≤ R * π (η t) ∧ r ≤ (L (η t) (η (t + 1))).re) :
    ((r / (2 * R * (Fintype.card κ : ℝ) * (D : ℝ) ^ 2) : ℝ) : EReal) ≤
      DaviesMFHeis.matGap L := by
  set Lr : κ → κ → ℝ := fun i j => (L i j).re with hLr
  have hLc : ∀ i j, L i j = ((Lr i j : ℝ) : ℂ) :=
    fun i j => Complex.ext (by simp [hLr]) (by simp [hreal])
  have hrowr : ∀ i, ∑ j, Lr i j = 0 := by
    intro i; have := congrArg Complex.re (hrow i); simpa [Complex.re_sum, hLr] using this
  have hrev' : ∀ i j, π i * Lr i j = π j * Lr j i := fun i j => hrev i j
  set W : κ → κ → ℝ := fun a b => π a * Lr a b with hW
  have hT : ∀ (f : κ → ℝ) a b, 0 ≤ W a b * (f a - f b) ^ 2 := by
    intro f a b
    by_cases hab : a = b
    · subst hab; simp
    · exact mul_nonneg (mul_nonneg (hpos a).le (hoff a b hab)) (sq_nonneg _)
  -- left invariance of π: ∑_i π_i (L f)_i = 0
  have hinv : ∀ f : κ → ℝ, ∑ i, π i * ∑ j, Lr i j * f j = 0 := by
    intro f
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i, π i * (Lr i j * f j) = (∑ i, π j * Lr j i) * f j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hrev']; ring
    rw [this, ← Finset.mul_sum, hrowr, mul_zero, zero_mul]
  unfold DaviesMFHeis.matGap DaviesMFHeis.gap DaviesMFHeis.gapOn
  apply le_sInf
  rintro _ ⟨μ, ⟨⟨v, -, hv0, hLv⟩, hμ0⟩, rfl⟩
  rw [EReal.coe_le_coe_iff]
  set a : κ → ℝ := fun i => (v i).re with ha
  set b : κ → ℝ := fun i => (v i).im with hb
  have hLv' : ∀ i, ∑ j, ((Lr i j : ℝ) : ℂ) * v j = μ * v i := by
    intro i
    have := congrFun hLv i
    rw [Matrix.toLin'_apply] at this
    simpa [mulVec, dotProduct, hLc] using this
  have hLa : ∀ i, ∑ j, Lr i j * a j = μ.re * a i - μ.im * b i := by
    intro i; have := congrArg Complex.re (hLv' i)
    simpa [Complex.re_sum, Complex.mul_re, ha, hb] using this
  have hLb : ∀ i, ∑ j, Lr i j * b j = μ.re * b i + μ.im * a i := by
    intro i; have := congrArg Complex.im (hLv' i)
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at this
    simp only [hb, ha, this]
  -- mean zero
  have hma := hinv a
  have hmb := hinv b
  simp_rw [hLa] at hma
  simp_rw [hLb] at hmb
  set Sa := ∑ i, π i * a i with hSa
  set Sb := ∑ i, π i * b i with hSb
  have e1 : μ.re * Sa - μ.im * Sb = 0 := by
    rw [← hma, hSa, hSb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have e2 : μ.re * Sb + μ.im * Sa = 0 := by
    rw [← hmb, hSa, hSb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hμn : μ.re ^ 2 + μ.im ^ 2 ≠ 0 := by
    intro h
    apply hμ0
    have h1 : μ.re = 0 := by nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
    have h2 : μ.im = 0 := by nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
    exact Complex.ext h1 h2
  have hSa0 : Sa = 0 := by
    have : (μ.re ^ 2 + μ.im ^ 2) * Sa = 0 := by linear_combination μ.re * e1 + μ.im * e2
    exact (mul_eq_zero.1 this).resolve_left hμn
  have hSb0 : Sb = 0 := by
    have : (μ.re ^ 2 + μ.im ^ 2) * Sb = 0 := by linear_combination -μ.im * e1 + μ.re * e2
    exact (mul_eq_zero.1 this).resolve_left hμn
  -- Dirichlet
  have hDa := dirichlet Lr π hrowr hrev' a
  have hDb := dirichlet Lr π hrowr hrev' b
  simp_rw [hLa] at hDa
  simp_rw [hLb] at hDb
  set Ta := ∑ i, ∑ j, π i * Lr i j * (a i - a j) ^ 2 with hTa
  set Tb := ∑ i, ∑ j, π i * Lr i j * (b i - b j) ^ 2 with hTb
  set N := ∑ i, π i * (a i ^ 2 + b i ^ 2) with hN
  have hEN : μ.re * N = -(1 / 2) * (Ta + Tb) := by
    have : μ.re * N = ∑ i, π i * a i * (μ.re * a i - μ.im * b i) +
        ∑ i, π i * b i * (μ.re * b i + μ.im * a i) := by
      rw [hN, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, hDa, hDb]; ring
  have hTa0 : 0 ≤ Ta := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hT a i j
  have hTb0 : 0 ≤ Tb := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hT b i j
  have hNpos : 0 < N := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    have hi' : 0 < a i ^ 2 + b i ^ 2 := by
      rcases lt_or_eq_of_le (add_nonneg (sq_nonneg (a i)) (sq_nonneg (b i))) with h | h
      · exact h
      · exfalso; apply hi
        have h1 : a i = 0 := by nlinarith [sq_nonneg (a i), sq_nonneg (b i)]
        have h2 : b i = 0 := by nlinarith [sq_nonneg (a i), sq_nonneg (b i)]
        exact Complex.ext h1 h2
    have hle := Finset.single_le_sum (f := fun j => π j * (a j ^ 2 + b j ^ 2))
      (fun j _ => mul_nonneg (hpos j).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (Finset.mem_univ i)
    exact lt_of_lt_of_le (mul_pos (hpos i) hi') hle
  -- center-path comparison
  have hcmp : ∀ f : κ → ℝ, ∑ i, π i * f i = 0 →
      r * ∑ i, π i * f i ^ 2 ≤
        (Fintype.card κ : ℝ) * (D : ℝ) ^ 2 * R * ∑ a', ∑ b', W a' b' * (f a' - f b') ^ 2 := by
    intro f hf
    set T := ∑ a', ∑ b', W a' b' * (f a' - f b') ^ 2 with hTdef
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hT f i j
    have hx : ∀ x, r * (π x * (f x - f m) ^ 2) ≤ (D : ℝ) ^ 2 * R * T := by
      intro x
      obtain ⟨ℓ, hℓ, η, h0, hl, hst⟩ := hpath x
      have hpx := hpos x
      set W' : κ → κ → ℝ := fun a' b' => R / π x * W a' b' with hW'
      have hT' : ∀ a' b', 0 ≤ W' a' b' * (f a' - f b') ^ 2 := by
        intro a' b'
        simp only [hW']
        rw [mul_assoc]
        exact mul_nonneg (div_nonneg hR.le hpx.le) (hT f a' b')
      have hstep : ∀ t < ℓ, r ≤ W' (η t) (η (t + 1)) := by
        intro t ht
        obtain ⟨h1, h2⟩ := hst t ht
        simp only [hW', hW, hLr]
        rw [div_mul_eq_mul_div, le_div_iff₀ hpx]
        have hp := hpos (η t)
        nlinarith [mul_le_mul h1 h2 hr.le (by positivity : (0:ℝ) ≤ R * π (η t))]
      have h := path_bound W' f hT' r hr D ℓ hℓ η hstep
      rw [h0, hl] at h
      have hsplit : ∑ a', ∑ b', W' a' b' * (f a' - f b') ^ 2 = R / π x * T := by
        rw [hTdef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        simp only [hW']; ring
      rw [hsplit] at h
      have := mul_le_mul_of_nonneg_left h hpx.le
      have e : π x * ((D : ℝ) ^ 2 * (R / π x * T)) = (D : ℝ) ^ 2 * R * T := by
        field_simp
      have e2 : r * (π x * (f x - f m) ^ 2) = π x * (r * (f x - f m) ^ 2) := by ring
      rw [e2]; linarith
    have hsh := var_le_shift π hsum f hf (f m)
    have hs : r * ∑ i, π i * (f i - f m) ^ 2 ≤
        ∑ _i : κ, (D : ℝ) ^ 2 * R * T := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hx x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    linarith [mul_le_mul_of_nonneg_left hsh hr.le]
  have hCa := hcmp a (by rw [← hSa0])
  have hCb := hcmp b (by rw [← hSb0])
  have hNle : r * N ≤ (Fintype.card κ : ℝ) * (D : ℝ) ^ 2 * R * (Ta + Tb) := by
    have hN' : N = ∑ i, π i * a i ^ 2 + ∑ i, π i * b i ^ 2 := by
      rw [hN, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    have e1 : ∑ a', ∑ b', W a' b' * (a a' - a b') ^ 2 = Ta := rfl
    have e2 : ∑ a', ∑ b', W a' b' * (b a' - b b') ^ 2 = Tb := rfl
    rw [e1] at hCa; rw [e2] at hCb
    rw [hN', mul_add]; linarith
  -- conclude
  have hmu : -μ.re = (Ta + Tb) / 2 / N := by
    field_simp; linarith [hEN]
  rw [show (-μ.re : ℝ) = -μ.re from rfl, hmu]
  by_cases hK : 2 * R * (Fintype.card κ : ℝ) * (D : ℝ) ^ 2 = 0
  · rw [hK, div_zero]; positivity
  · have hK' : 0 < 2 * R * (Fintype.card κ : ℝ) * (D : ℝ) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hK)
    rw [div_le_div_iff₀ hK' hNpos]
    nlinarith
