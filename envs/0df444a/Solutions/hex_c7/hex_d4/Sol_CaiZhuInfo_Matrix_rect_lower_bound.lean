-- Prove2me | solution 1 for CaiZhuInfo.Matrix.rect_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:35.90839+00:00
-- url     : https://prove2.me/submissions/dc18a58b-0f42-46dc-ba80-7801cd5c0391

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel
import Theorems.hex_70.hex_c4.Thm_CaiZhuInfo_Matrix_matrix_prediction_bound

open MeasureTheory
open scoped Classical ENNReal
open CaiZhuInfo.Matrix

namespace CZ_RECT

noncomputable def ph (t : ℝ) : ℝ := t * Real.logb 2 t

theorem ph_mul (x y : ℝ) : ph (x * y) = y * ph x + x * ph y := by
  by_cases hx : x = 0
  · simp [ph, hx]
  by_cases hy : y = 0
  · simp [ph, hy]
  unfold ph; rw [Real.logb_mul hx hy]; ring

theorem entropy_eq {A : Type} [Fintype A] (v : A → ℝ) :
    FuchsVdGraaf.entropy v = -∑ a, ph (v a) := rfl

theorem mass_indep {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (x : X) (y : Y) :
    mass (independentLaw (uniformLaw X) (uniformLaw Y)) (x, y) =
      (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ := by
  unfold mass independentLaw uniformLaw
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
    · simp [PMF.uniformOfFintype_apply, ENNReal.toReal_mul]
    · intro b _ hb; simp [Prod.ext_iff, Ne.symm hb]
    · simp
  · intro b _ hb
    rw [PMF.map_apply, tsum_fintype]
    simp [Prod.ext_iff, Ne.symm hb]
  · simp


theorem sum_mul_neg_sum {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → ℝ) (f : κ → ι → ℝ) :
    ∑ i, c i * -∑ k, f k i = -∑ k, ∑ i, c i * f k i := by
  simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

section rect
variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] [Nonempty X] [Nonempty Y]

noncomputable def uX (X : Type) [Fintype X] : ℝ := (Fintype.card X : ℝ)⁻¹

theorem uX_pos (X : Type) [Fintype X] [Nonempty X] : 0 < uX X := by
  unfold uX; exact inv_pos.2 (by exact_mod_cast Fintype.card_pos)

theorem sum_uX (X : Type) [Fintype X] [Nonempty X] : ∑ _x : X, uX X = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold uX
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem mass_indep' (x : X) (y : Y) :
    mass (independentLaw (uniformLaw X) (uniformLaw Y)) (x, y) = uX X * uX Y := mass_indep x y

theorem finiteCost_rect (a : H → X → ℝ) (B : H → Y → ℝ) :
    finiteCost (independentLaw (uniformLaw X) (uniformLaw Y)) (fun x y h => a h x * B h y) =
      ∑ h, ((∑ y, uX Y * B h y) * (∑ x, uX X * ph (a h x) - ph (∑ x, uX X * a h x)) +
        (∑ x, uX X * a h x) * (∑ y, uX Y * ph (B h y) - ph (∑ y, uX Y * B h y))) := by
  unfold finiteCost
  simp only [mass_indep', entropy_eq]
  have h1 : ∑ _x : X, uX X * uX Y = uX Y := by
    rw [← Finset.sum_mul, sum_uX, one_mul]
  have h2 : ∑ _y : Y, uX X * uX Y = uX X := by
    rw [← Finset.mul_sum, sum_uX, mul_one]
  have h3 : ∀ y h, (∑ x, uX X * uX Y * (a h x * B h y)) / uX Y = (∑ x, uX X * a h x) * B h y := by
    intro y h
    rw [div_eq_iff (ne_of_gt (uX_pos Y)), Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∀ x h, (∑ y, uX X * uX Y * (a h x * B h y)) / uX X = a h x * ∑ y, uX Y * B h y := by
    intro x h
    rw [div_eq_iff (ne_of_gt (uX_pos X)), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h1, h2]
  simp only [h3, h4]
  simp only [ph_mul]
  simp only [sum_mul_neg_sum]
  have h5 : ∀ x : X, ∑ y : Y, uX X * uX Y * -∑ h, (B h y * ph (a h x) + a h x * ph (B h y)) =
      -∑ h, ∑ y : Y, uX X * uX Y * (B h y * ph (a h x) + a h x * ph (B h y)) := fun x =>
    sum_mul_neg_sum _ _
  simp only [Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset H))]
  rw [show ∀ (P1 P2 P3 : H → ℝ), -∑ h, P1 h + -∑ h, P2 h - 2 * -∑ h, P3 h =
      ∑ h, (-P1 h - P2 h + 2 * P3 h) by
    intro P1 P2 P3
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hA : ∑ y, uX Y * (B h y * ph (∑ x, uX X * a h x) + (∑ x, uX X * a h x) * ph (B h y)) =
      (∑ y, uX Y * B h y) * ph (∑ x, uX X * a h x) + (∑ x, uX X * a h x) * ∑ y, uX Y * ph (B h y) := by
    generalize (∑ x, uX X * a h x) = c
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hB : ∑ x, uX X * ((∑ y, uX Y * B h y) * ph (a h x) + a h x * ph (∑ y, uX Y * B h y)) =
      (∑ y, uX Y * B h y) * ∑ x, uX X * ph (a h x) + (∑ x, uX X * a h x) * ph (∑ y, uX Y * B h y) := by
    generalize (∑ y, uX Y * B h y) = c
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hC : ∑ x, ∑ y, uX X * uX Y * (B h y * ph (a h x) + a h x * ph (B h y)) =
      (∑ y, uX Y * B h y) * ∑ x, uX X * ph (a h x) + (∑ x, uX X * a h x) * ∑ y, uX Y * ph (B h y) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := (Finset.univ : Finset Y)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hA, hB, hC]
  ring
end rect

theorem ph_eq (t : ℝ) : ph t = t * Real.log t / Real.log 2 := by
  unfold ph Real.logb; ring

theorem ph_jensen {ι : Type} [Fintype ι] (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hv : ∀ i, 0 ≤ v i) : ph (∑ i, w i * v i) ≤ ∑ i, w i * ph (v i) := by
  have := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := w) (p := v)
    (fun i _ => hw i) hw1 (fun i _ => Set.mem_Ici.2 (hv i))
  simp only [smul_eq_mul] at this
  simp only [ph_eq]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ∑ i, w i * (v i * Real.log (v i) / Real.log 2) =
      (∑ i, w i * (v i * Real.log (v i))) / Real.log 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact div_le_div_of_nonneg_right this h2.le

theorem GX_nonneg {X : Type} [Fintype X] [Nonempty X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x) :
    0 ≤ ∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x) := by
  have := ph_jensen (fun _ => uX X) a (fun _ => (uX_pos X).le) (sum_uX X) ha
  linarith

noncomputable def pmfR {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) : PMF α :=
  PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), h1, ENNReal.ofReal_one])

theorem mass_pmfR {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (i : α) : mass (pmfR w hw h1) i = w i := by
  unfold mass pmfR; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw i)]

theorem mean_pmfR {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (g : α → ℝ) : mean (pmfR w hw h1) g = ∑ i, w i * g i := by
  unfold mean; simp only [mass_pmfR]

theorem ud_rect {X : Type} [Fintype X] [Nonempty X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hA : 0 < ∑ x, uX X * a x) (hw : ∀ x, 0 ≤ uX X * a x / ∑ x, uX X * a x)
    (h1 : ∑ x, uX X * a x / ∑ x, uX X * a x = 1) :
    (∑ x, uX X * a x) * uniformDivergence (pmfR (fun x => uX X * a x / ∑ x, uX X * a x) hw h1) =
      ∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x) := by
  have hu := uX_pos X
  set S := ∑ x, a x with hS
  have hAS : ∑ x, uX X * a x = uX X * S := by rw [hS, Finset.mul_sum]
  have hSpos : 0 < S := by
    rw [hAS] at hA; exact pos_of_mul_pos_right hA hu.le
  unfold uniformDivergence finiteEntropy logTwo
  rw [entropy_eq]
  simp only [mass_pmfR]
  simp only [hAS]
  have e1 : ∀ x, ph (uX X * a x / (uX X * S)) = a x * ph (1 / S) + 1 / S * ph (a x) := by
    intro x; rw [← ph_mul]; congr 1; field_simp
  simp only [e1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← hS]
  have hN : Real.logb 2 (Fintype.card X) = - Real.logb 2 (uX X) := by
    unfold uX; rw [Real.logb_inv, neg_neg]
  rw [hN]
  unfold ph
  rw [Real.logb_mul hu.ne' hSpos.ne', one_div, Real.logb_inv]
  field_simp
  ring


section err
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]

noncomputable def gsc (f : X → Y → Z) (a : X → ℝ) (y : Y) (z : Z) : ℝ :=
  ∑ x, a x * (if z = f x y then 0 else 1)

noncomputable def zsel (f : X → Y → Z) (a : X → ℝ) (y : Y) : Z :=
  Classical.choose (Finset.exists_min_image Finset.univ (gsc f a y) Finset.univ_nonempty)

theorem zsel_min (f : X → Y → Z) (a : X → ℝ) (y : Y) (z : Z) :
    gsc f a y (zsel f a y) ≤ gsc f a y z :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ (gsc f a y) Finset.univ_nonempty)).2
    z (Finset.mem_univ _)

/-- weighted error of the derandomized decoder is at most the randomized one. -/
theorem dec_le (f : X → Y → Z) (a : X → ℝ) (b : Z → Y → ℝ) (wX : X → ℝ) (wY : Y → ℝ)
    (hb : ∀ z y, 0 ≤ b z y) (hwY : ∀ y, 0 ≤ wY y) :
    ∑ x, ∑ y, (wX x * a x) * (wY y * ∑ z, b z y) *
        (if zsel f (fun x => wX x * a x) y = f x y then 0 else 1) ≤
      ∑ x, ∑ y, wX x * wY y * ∑ z, (if z = f x y then 0 else a x * b z y) := by
  have L : ∑ x, ∑ y, (wX x * a x) * (wY y * ∑ z, b z y) *
        (if zsel f (fun x => wX x * a x) y = f x y then 0 else 1) =
      ∑ y, wY y * ((∑ z, b z y) * gsc f (fun x => wX x * a x) y (zsel f (fun x => wX x * a x) y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold gsc
    generalize (∑ z, b z y) = Bv
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have R : ∑ x, ∑ y, wX x * wY y * ∑ z, (if z = f x y then 0 else a x * b z y) =
      ∑ y, wY y * ∑ z, b z y * gsc f (fun x => wX x * a x) y z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold gsc
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [L, R]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hwY y)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (zsel_min f _ y z) (hb z y)


variable [Nonempty X] [Nonempty Y]

theorem perh (f : X → Y → Z) (Lc c K0 : ℝ) (hLc : 0 ≤ Lc) (hc : 0 ≤ c)
    (hbound : ∀ (p : PMF X) (q : PMF Y) (z : Y → Z),
      (Lc * (1 - c * mean p (fun x => mean q (fun y => if z y = f x y then 0 else 1))) - K0 ≤
        uniformDivergence p + uniformDivergence q) ∧
      (mean p (fun x => mean q (fun y => if z y = f x y then 0 else 1)) = 0 →
        Lc ≤ uniformDivergence p + uniformDivergence q))
    (a : X → ℝ) (b : Z → Y → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ z y, 0 ≤ b z y) :
    0 ≤ (∑ y, uX Y * ∑ z, b z y) * (∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x)) +
        (∑ x, uX X * a x) * (∑ y, uX Y * ph (∑ z, b z y) - ph (∑ y, uX Y * ∑ z, b z y)) ∧
    ((∑ x, uX X * a x) * (∑ y, uX Y * ∑ z, b z y)) * (Lc - K0) -
        Lc * c * (∑ x, ∑ y, uX X * uX Y * ∑ z, (if z = f x y then 0 else a x * b z y)) ≤
      (∑ y, uX Y * ∑ z, b z y) * (∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x)) +
        (∑ x, uX X * a x) * (∑ y, uX Y * ph (∑ z, b z y) - ph (∑ y, uX Y * ∑ z, b z y)) ∧
    ((∑ x, ∑ y, uX X * uX Y * ∑ z, (if z = f x y then 0 else a x * b z y)) = 0 →
      ((∑ x, uX X * a x) * (∑ y, uX Y * ∑ z, b z y)) * Lc ≤
      (∑ y, uX Y * ∑ z, b z y) * (∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x)) +
        (∑ x, uX X * a x) * (∑ y, uX Y * ph (∑ z, b z y) - ph (∑ y, uX Y * ∑ z, b z y))) := by
  set Bv : Y → ℝ := fun y => ∑ z, b z y with hBv
  have hBv0 : ∀ y, 0 ≤ Bv y := fun y => Finset.sum_nonneg fun z _ => hb z y
  set A := ∑ x, uX X * a x with hAdef
  set Bb := ∑ y, uX Y * Bv y with hBbdef
  set e := ∑ x, ∑ y, uX X * uX Y * ∑ z, (if z = f x y then 0 else a x * b z y) with hedef
  have hGX := GX_nonneg a ha
  have hGY := GX_nonneg Bv hBv0
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => mul_nonneg (uX_pos X).le (ha x)
  have hB0 : 0 ≤ Bb := Finset.sum_nonneg fun y _ => mul_nonneg (uX_pos Y).le (hBv0 y)
  have he0 : 0 ≤ e := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (uX_pos X).le (uX_pos Y).le) (Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact le_refl _
      · exact mul_nonneg (ha x) (hb z y))
  have hnn : 0 ≤ Bb * (∑ x, uX X * ph (a x) - ph A) + A * (∑ y, uX Y * ph (Bv y) - ph Bb) :=
    add_nonneg (mul_nonneg hB0 hGX) (mul_nonneg hA0 hGY)
  refine ⟨hnn, ?_⟩
  by_cases hP : 0 < A ∧ 0 < Bb
  · obtain ⟨hApos, hBpos⟩ := hP
    have hwX : ∀ x, 0 ≤ uX X * a x / A := fun x =>
      div_nonneg (mul_nonneg (uX_pos X).le (ha x)) hA0
    have h1X : ∑ x, uX X * a x / A = 1 := by rw [← Finset.sum_div, div_self hApos.ne']
    have hwY : ∀ y, 0 ≤ uX Y * Bv y / Bb := fun y =>
      div_nonneg (mul_nonneg (uX_pos Y).le (hBv0 y)) hB0
    have h1Y : ∑ y, uX Y * Bv y / Bb = 1 := by rw [← Finset.sum_div, div_self hBpos.ne']
    have hDX := ud_rect a ha hApos hwX h1X
    have hDY := ud_rect Bv hBv0 hBpos hwY h1Y
    set p := pmfR (fun x => uX X * a x / A) hwX h1X
    set q := pmfR (fun y => uX Y * Bv y / Bb) hwY h1Y
    set z := zsel f (fun x => uX X * a x)
    have hbd := hbound p q z
    set η := mean p (fun x => mean q (fun y => if z y = f x y then 0 else 1)) with hηdef
    clear_value A Bb
    rw [← hAdef] at hDX
    rw [← hBbdef] at hDY
    have hη : A * Bb * η = ∑ x, ∑ y, (uX X * a x) * (uX Y * ∑ z, b z y) *
        (if zsel f (fun x => uX X * a x) y = f x y then 0 else 1) := by
      rw [hηdef, mean_pmfR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mean_pmfR, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp
      rfl
    have hdec := dec_le f a b (fun _ => uX X) (fun _ => uX Y) hb (fun _ => (uX_pos Y).le)
    have hηe : A * Bb * η ≤ e := by rw [hη]; exact hdec
    have hη0 : 0 ≤ η := by
      rw [hηdef, mean_pmfR]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hwX x) (by
        rw [mean_pmfR]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (hwY y) (by split_ifs <;> norm_num))
    have hid : Bb * (∑ x, uX X * ph (a x) - ph A) + A * (∑ y, uX Y * ph (Bv y) - ph Bb) =
        A * Bb * (uniformDivergence p + uniformDivergence q) := by
      rw [← hDX, ← hDY]; ring
    rw [hid]
    have hPpos : 0 < A * Bb := mul_pos hApos hBpos
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hbd.1 hPpos.le
      have h2 : Lc * c * (A * Bb * η) ≤ Lc * c * e := mul_le_mul_of_nonneg_left hηe (mul_nonneg hLc hc)
      have h3 : A * Bb * (Lc * (1 - c * η) - K0) = A * Bb * (Lc - K0) - Lc * c * (A * Bb * η) := by ring
      linarith
    · intro he
      have hz : A * Bb * η = 0 := le_antisymm (he ▸ hηe) (mul_nonneg hPpos.le hη0)
      have hη' : η = 0 := by
        rcases mul_eq_zero.1 hz with h | h
        · exact absurd h hPpos.ne'
        · exact h
      exact mul_le_mul_of_nonneg_left (hbd.2 hη') hPpos.le
  · have hP0 : A * Bb = 0 := by
      rcases not_and_or.1 hP with h | h
      · rw [le_antisymm (not_lt.1 h) hA0, zero_mul]
      · rw [le_antisymm (not_lt.1 h) hB0, mul_zero]
    rw [hP0]
    refine ⟨?_, fun _ => by rw [zero_mul]; exact hnn⟩
    have : 0 ≤ Lc * c * e := mul_nonneg (mul_nonneg hLc hc) he0
    linarith

end err

theorem swap3 {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] (c : X → Y → ℝ)
    (g : H → X → Y → ℝ) :
    ∑ x, ∑ y, c x y * ∑ h, g h x y = ∑ h, ∑ x, ∑ y, c x y * g h x y := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset H)).symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

theorem rect_generic {X Y Z H : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype H]
    [DecidableEq Z] [Nonempty Z] [Nonempty X] [Nonempty Y]
    (f : X → Y → Z) (Lc c K0 : ℝ) (hLc : 0 ≤ Lc) (hc : 0 ≤ c)
    (hbound : ∀ (p : PMF X) (q : PMF Y) (z : Y → Z),
      (Lc * (1 - c * mean p (fun x => mean q (fun y => if z y = f x y then 0 else 1))) - K0 ≤
        uniformDivergence p + uniformDivergence q) ∧
      (mean p (fun x => mean q (fun y => if z y = f x y then 0 else 1)) = 0 →
        Lc ≤ uniformDivergence p + uniformDivergence q))
    (a : H → X → ℝ) (b : H → Z → Y → ℝ)
    (ha : ∀ h x, 0 ≤ a h x) (hb : ∀ h z y, 0 ≤ b h z y)
    (hsum : ∀ x y, ∑ h, ∑ z, a h x * b h z y = 1) :
    0 ≤ finiteCost (independentLaw (uniformLaw X) (uniformLaw Y))
        (fun x y h => a h x * ∑ z, b h z y) ∧
    Lc * (1 - c * (∑ x, ∑ y, mass (independentLaw (uniformLaw X) (uniformLaw Y)) (x, y) *
        ∑ h, ∑ z, (if z = f x y then 0 else a h x * b h z y))) - K0 ≤
      finiteCost (independentLaw (uniformLaw X) (uniformLaw Y))
        (fun x y h => a h x * ∑ z, b h z y) ∧
    ((∑ x, ∑ y, mass (independentLaw (uniformLaw X) (uniformLaw Y)) (x, y) *
        ∑ h, ∑ z, (if z = f x y then 0 else a h x * b h z y)) = 0 →
      Lc ≤ finiteCost (independentLaw (uniformLaw X) (uniformLaw Y))
        (fun x y h => a h x * ∑ z, b h z y)) := by
  rw [finiteCost_rect a (fun h y => ∑ z, b h z y)]
  simp only [mass_indep']
  have P := fun h => perh f Lc c K0 hLc hc hbound (a h) (b h) (ha h) (hb h)
  have herr : (∑ x, ∑ y, uX X * uX Y * ∑ h, ∑ z, (if z = f x y then 0 else a h x * b h z y)) =
      ∑ h, ∑ x, ∑ y, uX X * uX Y * ∑ z, (if z = f x y then 0 else a h x * b h z y) := by
    exact swap3 (fun _ _ => uX X * uX Y)
      (fun h x y => ∑ z, (if z = f x y then 0 else a h x * b h z y))
  have hP1 : ∑ h, (∑ x, uX X * a h x) * (∑ y, uX Y * ∑ z, b h z y) = 1 := by
    have e1 : ∀ h, (∑ x, uX X * a h x) * (∑ y, uX Y * ∑ z, b h z y) =
        ∑ x, ∑ y, uX X * uX Y * (a h x * ∑ z, b h z y) := by
      intro h; rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ x, ∑ h, ∑ y, uX X * uX Y * (a h x * ∑ z, b h z y) = ∑ _y : Y, uX X * uX Y := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : ∑ i, a i x * ∑ z, b i z y = 1 := by
        rw [← hsum x y]; exact Finset.sum_congr rfl fun h _ => by rw [Finset.mul_sum]
      rw [← Finset.mul_sum, h1, mul_one]
    simp only [e2]
    rw [← Finset.sum_mul_sum, sum_uX, sum_uX, one_mul]
  rw [herr]
  refine ⟨Finset.sum_nonneg fun h _ => (P h).1, ?_, ?_⟩
  · have := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => (P h).2.1
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, ← Finset.mul_sum] at this
    linarith
  · intro h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => (by
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (uX_pos X).le (uX_pos Y).le) (Finset.sum_nonneg fun z _ => ?_)
      split_ifs
      · exact le_refl _
      · exact mul_nonneg (ha h x) (hb h z y) : 0 ≤ ∑ x, ∑ y, uX X * uX Y *
          ∑ z, (if z = f x y then 0 else a h x * b h z y)))).1 h0
    have := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => (P h).2.2 (hz h (Finset.mem_univ _))
    rw [← Finset.sum_mul, hP1, one_mul] at this
    exact this

end CZ_RECT

open CaiZhuInfo.Matrix in
theorem solution {F : Type} [Field F] [Fintype F]
    (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s) {H : Type} [Fintype H]
    (a : H → Mat F t m → ℝ) (b : H → Mat F t s → Mat F s m → ℝ)
    (ha : ∀ h x, 0 ≤ a h x) (hb : ∀ h z y, 0 ≤ b h z y)
    (hsum : ∀ x y, ∑ h, ∑ z, a h x * b h z y = 1) :
    let K : Mat F t m → Mat F s m → H → ℝ := fun x y h => a h x * ∑ z, b h z y
    let err : ℝ := ∑ x, ∑ y, mass (matrixPrior F t s m) (x, y) *
      ∑ h, ∑ z, (if z = matrixProduct x y then 0 else a h x * b h z y)
    let Q : ℝ := (Fintype.card F : ℝ) ^ (t * s)
    0 ≤ finiteCost (matrixPrior F t s m) K ∧
    (m : ℝ) * t * logTwo (Fintype.card F) * (1 - Q / (Q - 1) * err) - c₀ * kappa F t s ≤
      finiteCost (matrixPrior F t s m) K ∧
    (err = 0 → (m : ℝ) * t * logTwo (Fintype.card F) ≤ finiteCost (matrixPrior F t s m) K) := by
  intro K err Q
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hQ : (1 : ℝ) < Q := one_lt_pow₀ hq (Nat.mul_ne_zero (by omega) (by omega))
  have hc : 0 ≤ Q / (Q - 1) := div_nonneg (by linarith) (by linarith)
  have hL : 0 ≤ (m : ℝ) * t * logTwo (Fintype.card F) :=
    mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hq.le)
  exact CZ_RECT.rect_generic matrixProduct _ _ _ hL hc
    (fun p q z => matrix_prediction_bound m t s hm ht hts p q z) a b ha hb hsum

