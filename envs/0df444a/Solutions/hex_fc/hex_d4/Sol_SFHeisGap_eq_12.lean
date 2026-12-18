-- Prove2me | solution 1 for SFHeisGap.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:40:04.805728+00:00
-- url     : https://prove2.me/submissions/3d446419-f2ce-4f54-a2d9-683419698254

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic
import Theorems.hex_3c.hex_45.Thm_SFHeisGap_eq_16

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexOrder

open SFHeisGap

namespace L1S

/-! ### Asano's two-variable contraction lemma -/

lemma key_one (a b : ℂ) (ρ : ℝ) (h : ∀ u : ℂ, ‖u‖ < ρ → a + b * u ≠ 0) : ρ * ‖b‖ ≤ ‖a‖ := by
  by_contra hcon
  push Not at hcon
  have hb : b ≠ 0 := by
    intro hb; rw [hb, norm_zero, mul_zero] at hcon; linarith [norm_nonneg a]
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  apply h (-a / b)
  · rw [norm_div, norm_neg, div_lt_iff₀ hbn]; linarith
  · field_simp; ring

lemma asano2 (A B C D : ℂ)
    (h : ∀ u t : ℂ, ‖u‖ < 1 → ‖t‖ < 1 → A + B * u + C * t + D * u * t ≠ 0) :
    ∀ y : ℂ, ‖y‖ < 1 → A + D * y ≠ 0 := by
  intro y hy
  set ρ := (‖y‖ + 1) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hyρ : ‖y‖ < ρ := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg y) hyρ
  have hA : A ≠ 0 := by
    have := h 0 0 (by simp) (by simp)
    simpa using this
  -- the one-variable consequences on the circle of radius `ρ`
  have k1 : ∀ t : ℂ, ‖t‖ < 1 → ‖B + D * t‖ ≤ ‖A + C * t‖ := by
    intro t ht
    have := key_one (A + C * t) (B + D * t) 1 (fun u hu => by
      have := h u t hu ht
      intro h0; apply this; linear_combination h0)
    linarith
  have k2 : ∀ u : ℂ, ‖u‖ < 1 → ‖C + D * u‖ ≤ ‖A + B * u‖ := by
    intro u hu
    have := key_one (A + B * u) (C + D * u) 1 (fun t ht => by
      have := h u t hu ht
      intro h0; apply this; linear_combination h0)
    linarith
  have hρc : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hρc' : ‖(-(ρ : ℂ))‖ = ρ := by rw [norm_neg, hρc]
  have e1 := k1 (ρ : ℂ) (by rw [hρc]; exact hρ1)
  have e2 := k1 (-(ρ : ℂ)) (by rw [hρc']; exact hρ1)
  have e3 := k2 (ρ : ℂ) (by rw [hρc]; exact hρ1)
  have e4 := k2 (-(ρ : ℂ)) (by rw [hρc']; exact hρ1)
  have par : ∀ a b : ℂ, ‖a + b * ρ‖ ^ 2 + ‖a + b * (-(ρ : ℂ))‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ρ ^ 2 * ‖b‖ ^ 2 := by
    intro a b
    have := parallelogram_law_with_norm ℂ a (b * ρ)
    rw [show a + b * (-(ρ : ℂ)) = a - b * ρ by ring]
    rw [norm_mul, hρc] at this
    nlinarith [this]
  have sq1 : ‖B + D * ρ‖ ^ 2 ≤ ‖A + C * ρ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
  have sq2 : ‖B + D * (-(ρ : ℂ))‖ ^ 2 ≤ ‖A + C * (-(ρ : ℂ))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
  have sq3 : ‖C + D * ρ‖ ^ 2 ≤ ‖A + B * ρ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e3 2
  have sq4 : ‖C + D * (-(ρ : ℂ))‖ ^ 2 ≤ ‖A + B * (-(ρ : ℂ))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e4 2
  have E1 : ‖B‖ ^ 2 + ρ ^ 2 * ‖D‖ ^ 2 ≤ ‖A‖ ^ 2 + ρ ^ 2 * ‖C‖ ^ 2 := by
    have := par A C; have := par B D; nlinarith
  have E2 : ‖C‖ ^ 2 + ρ ^ 2 * ‖D‖ ^ 2 ≤ ‖A‖ ^ 2 + ρ ^ 2 * ‖B‖ ^ 2 := by
    have := par A B; have := par C D; nlinarith
  have hAD : ρ ^ 2 * ‖D‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have : 0 ≤ (1 - ρ ^ 2) * (‖B‖ ^ 2 + ‖C‖ ^ 2) := by
      apply mul_nonneg _ (by positivity); nlinarith
    nlinarith
  have hAD' : ρ * ‖D‖ ≤ ‖A‖ := by
    have h1 : (ρ * ‖D‖) ^ 2 ≤ ‖A‖ ^ 2 := by rw [mul_pow]; exact hAD
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h1
  intro h0
  have hDy : ‖A‖ = ‖D‖ * ‖y‖ := by
    rw [show A = -(D * y) by linear_combination h0, norm_neg, norm_mul]
  have hD : D ≠ 0 := by
    intro hD; rw [hD, zero_mul, add_zero] at h0; exact hA h0
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have : ‖D‖ * ‖y‖ < ρ * ‖D‖ := by nlinarith
  linarith


/-! ### Multi-variable contraction -/

/-- the monomial `z^x` -/
def mon {n : ℕ} (z : Fin n → ℂ) (x : Fin n → Fin 2) : ℂ := ∏ j, z j ^ (x j).val

lemma genPoly_eq {n : ℕ} (ψ : Tensor n) (z : Fin n → ℂ) : genPoly ψ z = ∑ x, ψ x * mon z x := rfl

lemma mon_cons {n : ℕ} (a : ℂ) (z : Fin n → ℂ) (b : Fin 2) (x : Fin n → Fin 2) :
    mon (Fin.cons a z : Fin (n + 1) → ℂ) (Fin.cons b x : Fin (n + 1) → Fin 2) = a ^ b.val * mon z x := by
  unfold mon
  rw [Fin.prod_univ_succ]
  simp

lemma sum_cons {X : Type*} [Fintype X] {S : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (S + 1) → X) → M) :
    ∑ x, F x = ∑ a, ∑ x' : Fin S → X, F (Fin.cons a x') := by
  rw [← (Fin.consEquiv (fun _ : Fin (S + 1) => X)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem contract (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : 1 < r * s) :
    ∀ (n : ℕ) (c : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ),
      (∀ u t : Fin n → ℂ, (∀ j, ‖u j‖ < r) → (∀ j, ‖t j‖ < s) →
        ∑ y, ∑ y', c y y' * mon u y * mon t y' ≠ 0) →
      ∑ y, c y y ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro c h
    have := h (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    simp only [mon, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    rw [Fintype.sum_unique] at this ⊢
    rwa [Fintype.sum_unique] at this
  | succ n ih =>
    intro c h
    set c' : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ := fun y y' =>
      c (Fin.cons 0 y) (Fin.cons 0 y') + c (Fin.cons 1 y) (Fin.cons 1 y') with hc'
    have hsum : ∑ y, c y y = ∑ y, c' y y := by
      rw [sum_cons, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    rw [hsum]
    apply ih c'
    intro u t hu ht
    -- the four coefficients
    set A := ∑ y, ∑ y', c (Fin.cons 0 y) (Fin.cons 0 y') * mon u y * mon t y'
    set B := ∑ y, ∑ y', c (Fin.cons 1 y) (Fin.cons 0 y') * mon u y * mon t y'
    set C := ∑ y, ∑ y', c (Fin.cons 0 y) (Fin.cons 1 y') * mon u y * mon t y'
    set D := ∑ y, ∑ y', c (Fin.cons 1 y) (Fin.cons 1 y') * mon u y * mon t y'
    have hexp : ∀ a b : ℂ, ∑ y, ∑ y', c y y' * mon (Fin.cons a u) y * mon (Fin.cons b t) y' =
        A + B * a + C * b + D * a * b := by
      intro a b
      rw [sum_cons, Fin.sum_univ_two]
      simp only [sum_cons (fun y' => _), Fin.sum_univ_two, mon_cons]
      simp only [A, B, C, D, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      have e : ∀ (p : ℂ) (x y : ℂ), True := fun _ _ _ => trivial
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y' _
      ring
    have hasano := asano2 A (B * r) (C * s) (D * (r * s)) (fun u' t' hu' ht' => by
      have hu0 : ∀ j, ‖(Fin.cons ((r : ℂ) * u') u : Fin (n + 1) → ℂ) j‖ < r := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
          nlinarith [norm_nonneg u']
        · simp only [Fin.cons_succ]; exact hu i
      have ht0 : ∀ j, ‖(Fin.cons ((s : ℂ) * t') t : Fin (n + 1) → ℂ) j‖ < s := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
          nlinarith [norm_nonneg t']
        · simp only [Fin.cons_succ]; exact ht i
      have := h _ _ hu0 ht0
      rw [hexp] at this
      intro h0; apply this
      push_cast
      linear_combination h0)
    have hy : ‖((1 / (r * s) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]
      exact hrs
    have := hasano _ hy
    have e2 : A + D * (r * s : ℂ) * ((1 / (r * s) : ℝ) : ℂ) = A + D := by
      push_cast
      field_simp
    rw [e2] at this
    have e3 : ∑ y, ∑ y', c' y y' * mon u y * mon t y' = A + D := by
      simp only [hc', A, D, add_mul, Finset.sum_add_distrib]
    rw [e3]
    exact this


/-! ### LY operators map `LY(s)` into `LY(r)` -/

lemma mon_append {n : ℕ} (z u : Fin n → ℂ) (x y : Fin n → Fin 2) :
    mon (Fin.append z u) (Fin.append x y) = mon z x * mon u y := by
  unfold mon
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma genPoly_flatten {n : ℕ} (K : QOp n) (z u : Fin n → ℂ) :
    genPoly (flatten K) (Fin.append z u) = ∑ x, ∑ y, K x y * mon z x * mon u y := by
  rw [genPoly_eq]
  rw [← (Fin.appendEquiv n n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have e1 : (Fin.appendEquiv n n) (x, y) = Fin.append x y := rfl
  rw [e1, mon_append]
  simp only [flatten, Fin.append_left, Fin.append_right]
  ring

lemma append_lt {n : ℕ} (z u : Fin n → ℂ) (r : ℝ) (hz : ∀ j, ‖z j‖ < r) (hu : ∀ j, ‖u j‖ < r) :
    ∀ j, ‖(Fin.append z u) j‖ < r := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact hz i
  · rw [Fin.append_right]; exact hu i

theorem ly_apply {n : ℕ} (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : 1 < r * s) (K : QOp n)
    (hK : IsLY r (flatten K)) (w : Tensor n) (hw : IsLY s w) : IsLY r (K *ᵥ w) := by
  intro z hz
  have hc := contract r s hr hs hrs n (fun y y' => (∑ x, K x y * mon z x) * w y') (fun u t hu ht => by
    have h1 := hK (Fin.append z u) (append_lt z u r hz hu)
    have h2 := hw t ht
    rw [genPoly_flatten] at h1
    rw [genPoly_eq] at h2
    have e : ∑ y, ∑ y', (∑ x, K x y * mon z x) * w y' * mon u y * mon t y' =
        (∑ x, ∑ y, K x y * mon z x * mon u y) * (∑ y', w y' * mon t y') := by
      calc ∑ y, ∑ y', (∑ x, K x y * mon z x) * w y' * mon u y * mon t y'
          = ∑ y, ((∑ x, K x y * mon z x) * mon u y) * (∑ y', w y' * mon t y') := by
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y' _
            ring
        _ = (∑ y, (∑ x, K x y * mon z x) * mon u y) * (∑ y', w y' * mon t y') := by
            rw [Finset.sum_mul]
        _ = (∑ x, ∑ y, K x y * mon z x * mon u y) * (∑ y', w y' * mon t y') := by
            congr 1
            simp only [Finset.sum_mul]
            exact Finset.sum_comm
    rw [e]
    exact mul_ne_zero h1 h2)
  have e2 : genPoly (K *ᵥ w) z = ∑ y, (∑ x, K x y * mon z x) * w y := by
    rw [genPoly_eq]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e2]
  exact hc

end L1S


namespace L1S

theorem squeeze_all {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi)
    (s : ℝ) (hs1 : 1 / r < s) (hs2 : s ≤ r) (v : Fin n → ℂ) (hvj : ∀ j, ‖v j‖ < r) :
    ∃ z : Fin n → ℂ, (∀ j, ‖z j‖ < s) ∧
      genPoly ϕ z / genPoly ψ z = ((lphi / lstar : ℝ) : ℂ) * (genPoly ϕ v / genPoly ψ v) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs1
  have hrs : 1 < r * s := by
    have := hs1
    rw [div_lt_iff₀ hr0] at this
    linarith
  have hψv : genPoly ψ v ≠ 0 := hψLY v hvj
  have hgen_lin : ∀ (a b : Tensor n) (k : ℂ) (z : Fin n → ℂ),
      genPoly (a - k • b) z = genPoly a z - k * genPoly b z := by
    intro a b k z
    simp only [genPoly_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hgen_smul : ∀ (a : Tensor n) (k : ℂ) (z : Fin n → ℂ), genPoly (k • a) z = k * genPoly a z := by
    intro a k z
    simp only [genPoly_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  set α : ℝ := lphi / lstar with hα
  have hα0 : 0 < α := div_pos hlphi hlstar
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
  by_cases hϕv : genPoly ϕ v = 0
  · -- `ϕ` itself vanishes somewhere in the smaller polydisk
    have hzero : genPoly (K *ᵥ ϕ) v = 0 := by rw [hϕ, hgen_smul, hϕv, mul_zero]
    have hnotLY : ¬ IsLY s ϕ := fun hLY => ly_apply r s hr0 hs0 hrs K hKLY ϕ hLY v hvj hzero
    unfold IsLY IsLYn at hnotLY
    push Not at hnotLY
    obtain ⟨z, hz, hϕz⟩ := hnotLY
    exact ⟨z, hz, by rw [hϕz, hϕv]; simp⟩
  · set g := genPoly ϕ v / genPoly ψ v with hgdef
    have hg : g ≠ 0 := div_ne_zero hϕv hψv
    set c : ℂ := 1 / ((α : ℂ) * g) with hc
    set w : Tensor n := ψ - c • ϕ with hw
    have hKw : K *ᵥ w = (lstar : ℂ) • (ψ - (1 / g) • ϕ) := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hψ, hϕ, smul_sub, smul_smul, smul_smul]
      congr 2
      rw [hc, hα]
      have hl : (lstar : ℂ) ≠ 0 := by exact_mod_cast hlstar.ne'
      push_cast
      field_simp
    have hzero : genPoly (K *ᵥ w) v = 0 := by
      rw [hKw, hgen_smul, hgen_lin, hgdef]
      field_simp
      ring
    have hnotLY : ¬ IsLY s w := fun hwLY => ly_apply r s hr0 hs0 hrs K hKLY w hwLY v hvj hzero
    unfold IsLY IsLYn at hnotLY
    push Not at hnotLY
    obtain ⟨z, hz, hwz⟩ := hnotLY
    refine ⟨z, hz, ?_⟩
    have hzr : ∀ j, ‖z j‖ < r := fun j => lt_of_lt_of_le (hz j) hs2
    have hψz : genPoly ψ z ≠ 0 := hψLY z hzr
    rw [hw, hgen_lin] at hwz
    have h1 : genPoly ϕ z = (α : ℂ) * g * genPoly ψ z := by
      rw [hc] at hwz
      have hag : (α : ℂ) * g ≠ 0 := mul_ne_zero hαc hg
      field_simp at hwz
      linear_combination -hwz
    rw [h1]
    field_simp

lemma genPoly_cont {n : ℕ} (ψ : Tensor n) : Continuous (genPoly ψ) := by
  unfold genPoly
  apply continuous_finset_sum
  intro x _
  exact continuous_const.mul (continuous_finset_prod _ fun j _ => (continuous_apply j).pow _)

end L1S


namespace L1S

lemma genPoly_cons {n : ℕ} (χ : Tensor (n + 1)) (a : ℂ) (z : Fin n → ℂ) :
    genPoly χ (Fin.cons a z) = genPoly (fun x => χ (Fin.cons 0 x)) z +
      a * genPoly (fun x => χ (Fin.cons 1 x)) z := by
  rw [genPoly_eq, sum_cons, Fin.sum_univ_two]
  simp only [mon_cons, genPoly_eq, Finset.mul_sum, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem poly_zero (t : ℝ) (ht : 0 < t) :
    ∀ (n : ℕ) (χ : Tensor n), (∀ z : Fin n → ℂ, (∀ j, ‖z j‖ ≤ t) → genPoly χ z = 0) → χ = 0 := by
  intro n
  induction n with
  | zero =>
    intro χ h
    funext x
    have := h (fun i => i.elim0) (fun i => i.elim0)
    rw [genPoly_eq, Fintype.sum_eq_single x (fun y hy => absurd (Subsingleton.elim y x) hy)] at this
    simp only [mon, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    exact this
  | succ n ih =>
    intro χ h
    have h0 : (fun x => χ (Fin.cons 0 x)) = 0 := by
      apply ih
      intro z hz
      have := h (Fin.cons 0 z) (fun j => Fin.cases (by simp; exact ht.le) (fun i => by simpa using hz i) j)
      rw [genPoly_cons, zero_mul, add_zero] at this
      exact this
    have h1 : (fun x => χ (Fin.cons 1 x)) = 0 := by
      apply ih
      intro z hz
      have hz0 : ∀ j, ‖(Fin.cons (0 : ℂ) z : Fin (n + 1) → ℂ) j‖ ≤ t :=
        fun j => Fin.cases (by simp; exact ht.le) (fun i => by simpa using hz i) j
      have hzt : ∀ j, ‖(Fin.cons (t : ℂ) z : Fin (n + 1) → ℂ) j‖ ≤ t :=
        fun j => Fin.cases (by simp [abs_of_pos ht]) (fun i => by simpa using hz i) j
      have a0 := h _ hz0
      have a1 := h _ hzt
      rw [genPoly_cons] at a0 a1
      rw [zero_mul, add_zero] at a0
      rw [a0, zero_add] at a1
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      exact (mul_eq_zero.mp a1).resolve_left htc
    funext x
    rw [← Fin.cons_self_tail x]
    have hx0 := x 0
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h' | h'
    · rw [h']; exact congrFun h0 (Fin.tail x)
    · rw [h']; exact congrFun h1 (Fin.tail x)

lemma genPoly_diff {n : ℕ} (ψ : Tensor n) : Differentiable ℂ (genPoly ψ) := by
  unfold genPoly
  fun_prop

end L1S

open L1S Pointwise in
theorem eq15 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi) (hind : LinearIndependent ℂ ![ψ, ϕ])
    (s t : ℝ) (hs : 1 / r < s) (hst : s < t) (htr : t < r) :
    lphi / lstar * Metric.diam ((fun z => genPoly ϕ z / genPoly ψ z) '' Metric.closedBall 0 t)
      ≤ Metric.diam ((fun z => genPoly ϕ z / genPoly ψ z) '' Metric.closedBall 0 s) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have ht0 : 0 < t := by linarith
  set g : (Fin n → ℂ) → ℂ := fun z => genPoly ϕ z / genPoly ψ z with hgdef
  set α : ℝ := lphi / lstar with hα
  have hα0 : 0 < α := div_pos hlphi hlstar
  -- the scaled image lies in the smaller image
  have hsub : α • (g '' Metric.closedBall 0 t) ⊆ g '' Metric.closedBall 0 s := by
    rintro w ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    have hvn : ‖v‖ ≤ t := by simpa using hv
    have hvj : ∀ j, ‖v j‖ < r := fun j => lt_of_le_of_lt (norm_le_pi_norm v j) (lt_of_le_of_lt hvn htr)
    obtain ⟨z, hz, hgz⟩ := squeeze_all r hr K hKLY ψ ϕ lstar lphi hψ hlstar hψLY hϕ hlphi s hs
      (by linarith) v hvj
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hs0.le).mpr fun j => (hz j).le
    · simp only [hgdef]
      rw [hgz, Complex.real_smul]
  -- the smaller image is bounded
  have hbdd : Bornology.IsBounded (g '' Metric.closedBall 0 s) := by
    apply IsCompact.isBounded
    apply (isCompact_closedBall (0 : Fin n → ℂ) s).image_of_continuousOn
    apply ContinuousOn.div (genPoly_cont ϕ).continuousOn (genPoly_cont ψ).continuousOn
    intro z hz
    have hzn : ‖z‖ ≤ s := by simpa using hz
    exact hψLY z fun j => lt_of_le_of_lt (norm_le_pi_norm z j) (by linarith)
  have h1 := Metric.diam_mono hsub hbdd
  rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos hα0] at h1
  exact h1

open L1S Pointwise in
theorem solution {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi) (hind : LinearIndependent ℂ ![ψ, ϕ]) :
    lphi / lstar ≤ 1 / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  set α : ℝ := lphi / lstar with hα
  have hα0 : 0 < α := div_pos hlphi hlstar
  by_contra hcon
  push Not at hcon
  set g : (Fin n → ℂ) → ℂ := fun z => genPoly ϕ z / genPoly ψ z with hgdef
  -- choose `s = a/r`, `t = r/a` with `s/t = a²/r² < α`
  set m₀ := min (r ^ 2) (α * r ^ 2) with hm₀
  have hm1 : 1 < m₀ := by
    rw [hm₀, lt_min_iff]
    constructor
    · nlinarith
    · rw [div_lt_iff₀ (by positivity)] at hcon; linarith
  set a := Real.sqrt ((1 + m₀) / 2) with ha
  have ha2 : a ^ 2 = (1 + m₀) / 2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha1 : 1 < a := by nlinarith
  have ham : a ^ 2 < m₀ := by rw [ha2]; linarith
  have har : a ^ 2 < r ^ 2 := lt_of_lt_of_le ham (min_le_left _ _)
  have haα : a ^ 2 < α * r ^ 2 := lt_of_lt_of_le ham (min_le_right _ _)
  have hara : a < r := by nlinarith
  set s := a / r with hs
  set t := r / a with ht
  have hs1 : 1 / r < s := by rw [hs]; exact div_lt_div_of_pos_right ha1 hr0
  have hst : s < t := by
    rw [hs, ht, div_lt_div_iff₀ hr0 ha0]; nlinarith
  have htr : t < r := by
    rw [ht, div_lt_iff₀ ha0]; nlinarith
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  have hst_lt : s / t < α := by
    rw [hs, ht, div_div_div_eq, div_lt_iff₀ (by positivity)]
    nlinarith
  -- the two diameter bounds
  have h15 := eq15 r hr K hK hKLY ψ ϕ lstar lphi hψ hlstar hψLY hϕ hlphi hind s t hs1 hst htr
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hne : genPoly ψ z ≠ 0 := hψLY z fun j => lt_of_le_of_lt (norm_le_pi_norm z j) hz
    have h1 : DifferentiableWithinAt ℂ (fun z => genPoly ϕ z * (genPoly ψ z)⁻¹) (Metric.ball 0 r) z :=
      ((genPoly_diff ϕ) z).differentiableWithinAt.mul
        (((genPoly_diff ψ) z).differentiableWithinAt.inv hne)
    simpa [hgdef, div_eq_mul_inv] using h1
  have h16 := SFHeisGap.eq_16 r g hdiff s t hs0 hst htr
  -- the diameter at radius `t` is positive
  have hbdd : Bornology.IsBounded (g '' Metric.closedBall 0 t) := by
    apply IsCompact.isBounded
    apply (isCompact_closedBall (0 : Fin n → ℂ) t).image_of_continuousOn
    apply ContinuousOn.div (genPoly_cont ϕ).continuousOn (genPoly_cont ψ).continuousOn
    intro z hz
    have hzn : ‖z‖ ≤ t := by simpa using hz
    exact hψLY z fun j => lt_of_le_of_lt (norm_le_pi_norm z j) (by linarith)
  have hpos : 0 < Metric.diam (g '' Metric.closedBall 0 t) := by
    rcases (Metric.diam_nonneg (s := g '' Metric.closedBall 0 t)).lt_or_eq with h | h
    · exact h
    · exfalso
      -- `g` is constant on the closed polydisk
      set c := g 0 with hc
      have hconst : ∀ z, (∀ j, ‖z j‖ ≤ t) → g z = c := by
        intro z hz
        have hz' : z ∈ Metric.closedBall (0 : Fin n → ℂ) t := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (pi_norm_le_iff_of_nonneg ht0.le).mpr hz
        have h0' : (0 : Fin n → ℂ) ∈ Metric.closedBall (0 : Fin n → ℂ) t := by
          simp [ht0.le]
        have := Metric.dist_le_diam_of_mem hbdd (Set.mem_image_of_mem g hz')
          (Set.mem_image_of_mem g h0')
        rw [← h] at this
        exact dist_le_zero.mp this
      have hzero : ϕ - c • ψ = 0 := by
        apply poly_zero t ht0 n
        intro z hz
        have hψz : genPoly ψ z ≠ 0 := hψLY z fun j => lt_of_le_of_lt (hz j) (by linarith)
        have := hconst z hz
        simp only [hgdef] at this
        simp only [genPoly_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← genPoly_eq, ← genPoly_eq]
        field_simp at this
        linear_combination this
      have := (LinearIndependent.pair_iff.mp hind) (-c) 1 (by
        rw [one_smul, neg_smul, neg_add_eq_sub]; exact hzero)
      exact one_ne_zero this.2
  have : α * Metric.diam (g '' Metric.closedBall 0 t) ≤ s / t * Metric.diam (g '' Metric.closedBall 0 t) :=
    le_trans h15 h16
  have := le_of_mul_le_mul_right this hpos
  linarith
