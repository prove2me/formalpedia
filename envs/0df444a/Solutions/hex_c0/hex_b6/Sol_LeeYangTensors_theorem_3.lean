-- Prove2me | solution 1 for LeeYangTensors.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:13:09.986496+00:00
-- url     : https://prove2.me/submissions/91a7c89c-49b7-4e15-b1ad-a11b63ede0ad

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Theorems.hex_b7.hex_17.Thm_LeeYangTensors_corollary_1
import Theorems.hex_a7.hex_ca.Thm_LeeYangTensors_theorem_2

open ComplexConjugate
open Matrix
open scoped ComplexOrder
open Filter Topology
open LeeYangTensors

namespace LYT3

def consEquiv2 (k : ℕ) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := by
    simp

lemma genPoly_cons {k : ℕ} (ψ : Tensor (k + 1)) (z : Fin (k + 1) → ℂ) :
    genPoly ψ z = genPoly (slice ψ 0) (Fin.tail z) + z 0 * genPoly (slice ψ 1) (Fin.tail z) := by
  unfold genPoly slice
  rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [if_neg (by decide), one_mul]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, if_true]
    ring

lemma genPoly_const_mul {k : ℕ} (a : ℂ) (φ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => a * φ x) z = a * genPoly φ z := by
  unfold genPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma asano {a b c d : ℂ} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h : ∀ z1 z2 : ℂ, ‖z1‖ < r1 → ‖z2‖ < r2 → a + z1 * b + z2 * c + z1 * z2 * d ≠ 0) :
    r1 * r2 * ‖d‖ ≤ ‖a‖ := by
  -- for fixed `z₂`, the affine function of `z₁` has no zero in `|z₁| < r₁`
  have h1 : ∀ z2 : ℂ, ‖z2‖ < r2 → r1 * ‖b + z2 * d‖ ≤ ‖a + z2 * c‖ := by
    intro z2 hz2
    by_contra hlt
    push Not at hlt
    have hne : b + z2 * d ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    set z1 : ℂ := -(a + z2 * c) / (b + z2 * d) with hz1
    have hz1n : ‖z1‖ < r1 := by
      rw [hz1, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hne)]
      linarith
    apply h z1 z2 hz1n hz2
    rw [hz1]
    field_simp
    ring
  have h2 : ∀ z1 : ℂ, ‖z1‖ < r1 → r2 * ‖c + z1 * d‖ ≤ ‖a + z1 * b‖ := by
    intro z1 hz1
    by_contra hlt
    push Not at hlt
    have hne : c + z1 * d ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    set z2 : ℂ := -(a + z1 * b) / (c + z1 * d) with hz2
    have hz2n : ‖z2‖ < r2 := by
      rw [hz2, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hne)]
      linarith
    apply h z1 z2 hz1 hz2n
    rw [hz2]
    field_simp
    ring
  by_contra hlt
  push Not at hlt
  have hd : 0 < ‖d‖ := by
    by_contra hd0
    push Not at hd0
    have : ‖d‖ = 0 := le_antisymm hd0 (norm_nonneg _)
    rw [this, mul_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg _))
  -- choose `t < 1` with `|a| < t r₁ r₂ |d|`
  set q : ℝ := ‖a‖ / (r1 * r2 * ‖d‖) with hq
  have hR : 0 < r1 * r2 * ‖d‖ := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hR]; exact hlt
  set t : ℝ := (1 + q) / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht]; linarith
  have hqt : ‖a‖ < t * (r1 * r2 * ‖d‖) := by
    have : ‖a‖ = q * (r1 * r2 * ‖d‖) := by rw [hq]; field_simp
    rw [this]
    exact mul_lt_mul_of_pos_right (by rw [ht]; linarith) hR
  -- evaluate at `z₂ = ± t r₂` and `z₁ = ± t r₁`, and use the parallelogram law
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℂ, T2 = ((t * r2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℂ, T1 = ((t * r1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs2 : ‖T2‖ = t * r2 := by
    rw [hT2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hs1 : ‖T1‖ = t * r1 := by
    rw [hT1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt2 : t * r2 < r2 := by nlinarith
  have hlt1 : t * r1 < r1 := by nlinarith
  have e1 : r1 * ‖b + T2 * d‖ ≤ ‖a + T2 * c‖ := h1 T2 (by rw [hs2]; exact hlt2)
  have e2 : r1 * ‖b - T2 * d‖ ≤ ‖a - T2 * c‖ := by
    have := h1 (-T2) (by rw [norm_neg, hs2]; exact hlt2)
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have e3 : r2 * ‖c + T1 * d‖ ≤ ‖a + T1 * b‖ := h2 T1 (by rw [hs1]; exact hlt1)
  have e4 : r2 * ‖c - T1 * d‖ ≤ ‖a - T1 * b‖ := by
    have := h2 (-T1) (by rw [norm_neg, hs1]; exact hlt1)
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have p1 := parallelogram_law_with_norm ℂ b (T2 * d)
  have p2 := parallelogram_law_with_norm ℂ a (T2 * c)
  have p3 := parallelogram_law_with_norm ℂ c (T1 * d)
  have p4 := parallelogram_law_with_norm ℂ a (T1 * b)
  rw [norm_mul, hs2] at p1 p2
  rw [norm_mul, hs1] at p3 p4
  have q1 : (r1 * ‖b + T2 * d‖) ^ 2 ≤ ‖a + T2 * c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e1 2
  have q2 : (r1 * ‖b - T2 * d‖) ^ 2 ≤ ‖a - T2 * c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e2 2
  have q3 : (r2 * ‖c + T1 * d‖) ^ 2 ≤ ‖a + T1 * b‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e3 2
  have q4 : (r2 * ‖c - T1 * d‖) ^ 2 ≤ ‖a - T1 * b‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e4 2
  have s1 : r1 ^ 2 * (2 * (‖b‖ ^ 2 + (t * r2 * ‖d‖) ^ 2)) ≤ 2 * (‖a‖ ^ 2 + (t * r2 * ‖c‖) ^ 2) := by
    rw [← p1, ← p2]
    calc r1 ^ 2 * (‖b + T2 * d‖ ^ 2 + ‖b - T2 * d‖ ^ 2)
        = (r1 * ‖b + T2 * d‖) ^ 2 + (r1 * ‖b - T2 * d‖) ^ 2 := by ring
      _ ≤ ‖a + T2 * c‖ ^ 2 + ‖a - T2 * c‖ ^ 2 := add_le_add q1 q2
  have s2 : r2 ^ 2 * (2 * (‖c‖ ^ 2 + (t * r1 * ‖d‖) ^ 2)) ≤ 2 * (‖a‖ ^ 2 + (t * r1 * ‖b‖) ^ 2) := by
    rw [← p3, ← p4]
    calc r2 ^ 2 * (‖c + T1 * d‖ ^ 2 + ‖c - T1 * d‖ ^ 2)
        = (r2 * ‖c + T1 * d‖) ^ 2 + (r2 * ‖c - T1 * d‖) ^ 2 := by ring
      _ ≤ ‖a + T1 * b‖ ^ 2 + ‖a - T1 * b‖ ^ 2 := add_le_add q3 q4
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hint : 0 ≤ (1 - t ^ 2) * (r1 ^ 2 * ‖b‖ ^ 2 + r2 ^ 2 * ‖c‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ht2) (by positivity)
  have key : (t * (r1 * r2 * ‖d‖)) ^ 2 ≤ ‖a‖ ^ 2 := by linarith [s1, s2, hint]
  have key' : t * (r1 * r2 * ‖d‖) ≤ ‖a‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp key
  linarith

lemma genPoly_add {k : ℕ} (φ₁ φ₂ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => φ₁ x + φ₂ x) z = genPoly φ₁ z + genPoly φ₂ z := by
  unfold genPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

def appEquiv (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin (n + n) → Fin 2) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd n i))
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Fin.append_left a b i
    · exact Fin.append_right a b i
  right_inv v := by
    funext c
    refine Fin.addCases (fun i => ?_) (fun i => ?_) c
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i

lemma genPoly_opTensor {n : ℕ} (P : QubitMatrix n) (w : Fin (n + n) → ℂ) :
    genPoly (opTensor P) w =
      ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2, P a b *
        ((∏ i : Fin n, if a i = 1 then w (Fin.castAdd n i) else 1) *
          ∏ i : Fin n, if b i = 1 then w (Fin.natAdd n i) else 1) := by
  unfold genPoly
  rw [← (appEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Fin.prod_univ_add]
  simp only [appEquiv, Equiv.coe_fn_mk, opTensor, Fin.append_left, Fin.append_right]

lemma genPoly_zero {m : ℕ} (ψ : Tensor m) : genPoly ψ (fun _ => 0) = ψ (fun _ => 0) := by
  unfold genPoly
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · rw [Finset.prod_eq_one]
    · ring
    · intro a _
      simp
  · intro v _ hv
    have : ∃ a, v a ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨a, ha⟩ := this
    have ha1 : v a = 1 := by
      revert ha
      generalize v a = u
      fin_cases u <;> simp
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha1]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

noncomputable def G2 {N : ℕ} (θ : (Fin N → Fin 2) → Tensor N) (z w : Fin N → ℂ) : ℂ :=
  genPoly (fun x => genPoly (θ x) w) z

lemma G2_cons {k : ℕ} (θ : (Fin (k + 1) → Fin 2) → Tensor (k + 1)) (z1 w1 : ℂ)
    (z w : Fin k → ℂ) :
    G2 θ (Fin.cons z1 z) (Fin.cons w1 w) =
      G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w
      + z1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 0 y)) z w
      + w1 * G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 1 y)) z w
      + z1 * w1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w := by
  unfold G2
  rw [genPoly_cons]
  simp only [Fin.tail_cons, Fin.cons_zero]
  have h : ∀ b : Fin 2, slice (fun x => genPoly (θ x) (Fin.cons w1 w)) b =
      fun x => genPoly (fun y => θ (Fin.cons b x) (Fin.cons 0 y)) w
        + w1 * genPoly (fun y => θ (Fin.cons b x) (Fin.cons 1 y)) w := by
    intro b
    funext x
    simp only [slice]
    rw [genPoly_cons]
    simp only [Fin.tail_cons, Fin.cons_zero]
    rfl
  rw [h 0, h 1, genPoly_add, genPoly_add, genPoly_const_mul, genPoly_const_mul]
  ring

lemma genPoly_fin0 (φ : Tensor 0) (z : Fin 0 → ℂ) : genPoly φ z = φ (fun a => a.elim0) := by
  unfold genPoly
  rw [Finset.sum_eq_single (fun a => a.elim0) (fun y _ hy => absurd (Subsingleton.elim y _) hy)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]

theorem full_contract : ∀ (N : ℕ) (θ : (Fin N → Fin 2) → Tensor N) (r r' : ℝ), 0 < r → 0 < r' →
    1 < r * r' →
    (∀ z w : Fin N → ℂ, (∀ a, ‖z a‖ < r) → (∀ a, ‖w a‖ < r') → G2 θ z w ≠ 0) →
    ∑ x, θ x x ≠ 0
  | 0, θ, r, r', _, _, _, h => by
      have h0 := h (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
      unfold G2 at h0
      rw [genPoly_fin0, genPoly_fin0] at h0
      rw [Finset.sum_eq_single (fun a => a.elim0) (fun y _ hy => absurd (Subsingleton.elim y _) hy)
        (fun h => absurd (Finset.mem_univ _) h)]
      exact h0
  | k + 1, θ, r, r', hr, hr', hrr, h => by
      have hsum : ∑ x, θ x x = ∑ x : Fin k → Fin 2,
          (θ (Fin.cons 0 x) (Fin.cons 0 x) + θ (Fin.cons 1 x) (Fin.cons 1 x)) := by
        rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
          ← Finset.sum_add_distrib]
        rfl
      rw [hsum]
      apply full_contract k (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y) +
        θ (Fin.cons 1 x) (Fin.cons 1 y)) r r' hr hr' hrr
      intro z w hz hw
      have hG' : G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y) +
          θ (Fin.cons 1 x) (Fin.cons 1 y)) z w =
          G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w +
            G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w := by
        unfold G2
        rw [← genPoly_add]
        congr 1
        funext x
        rw [genPoly_add]
      have hF : ∀ z1 w1 : ℂ, ‖z1‖ < r → ‖w1‖ < r' →
          G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w
          + z1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 0 y)) z w
          + w1 * G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 1 y)) z w
          + z1 * w1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w ≠ 0 := by
        intro z1 w1 hz1 hw1
        rw [← G2_cons]
        apply h
        · intro a
          refine Fin.cases ?_ (fun i => ?_) a
          · simpa using hz1
          · simpa using hz i
        · intro a
          refine Fin.cases ?_ (fun i => ?_) a
          · simpa using hw1
          · simpa using hw i
      have hA := hF 0 0 (by rw [norm_zero]; exact hr) (by rw [norm_zero]; exact hr')
      simp only [zero_mul, add_zero] at hA
      have hineq := asano hr hr' hF
      rw [hG']
      intro hzero
      have hda : G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w =
          -G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w := by
        linear_combination hzero
      rw [hda, norm_neg] at hineq
      have hpos := norm_pos_iff.mpr hA
      nlinarith

noncomputable def shrink {n : ℕ} (s : ℂ) (ψ : Tensor n) : Tensor n :=
  fun x => ψ x * ∏ a, if x a = 1 then s else 1

lemma genPoly_shrink {n : ℕ} (s : ℂ) (ψ : Tensor n) (z : Fin n → ℂ) :
    genPoly (shrink s ψ) z = genPoly ψ (fun a => s * z a) := by
  unfold genPoly shrink
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  split_ifs <;> ring

lemma continuous_prod_ite {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    Continuous (fun σ : ℂ => ∏ b, if P b then σ else 1) := by
  apply continuous_finsetProd
  intro b _
  by_cases hb : P b
  · simp only [hb, if_true]
    exact continuous_id
  · simp only [hb, if_false]
    exact continuous_const

def mono {n : ℕ} (s : Fin n → ℂ) (x : Fin n → Fin 2) : ℂ := ∏ a, if x a = 1 then s a else 1

lemma genPoly_eq_mono {n : ℕ} (φ : Tensor n) (s : Fin n → ℂ) :
    genPoly φ s = ∑ x, φ x * mono s x := rfl

lemma genPoly_opTensor_append {n : ℕ} (M : QubitMatrix n) (s t : Fin n → ℂ) :
    genPoly (opTensor M) (Fin.append s t) = ∑ x, ∑ y, M x y * (mono s x * mono t y) := by
  rw [genPoly_opTensor]
  simp only [Fin.append_left, Fin.append_right]
  rfl

lemma append_split {n : ℕ} (Z : Fin (n + n) → ℂ) :
    Z = Fin.append (fun i => Z (Fin.castAdd n i)) (fun i => Z (Fin.natAdd n i)) := by
  funext c
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.append_left]
  · rw [Fin.append_right]

lemma norm_append_lt {n : ℕ} (s t : Fin n → ℂ) (r : ℝ) (hs : ∀ a, ‖s a‖ < r)
    (ht : ∀ a, ‖t a‖ < r) : ∀ c, ‖Fin.append s t c‖ < r := by
  intro c
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.append_left]
    exact hs i
  · rw [Fin.append_right]
    exact ht i


lemma onQubit_mul_apply {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) (M : QubitMatrix n)
    (x y : Fin n → Fin 2) :
    (onQubit i U * M) x y = ∑ a : Fin 2, U (x i) a * M (Function.update x i a) y := by
  rw [Matrix.mul_apply]
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ a' ∈ (Finset.univ : Finset (Fin 2)),
      Function.update x i a = Function.update x i a' → a = a' := by
    intro a _ a' _ h
    have := congrFun h i
    simpa using this
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image (fun a : Fin 2 => Function.update x i a))), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [onQubit, Matrix.of_apply, Function.update_self]
    rw [if_pos]
    intro k hk
    rw [Function.update_of_ne hk]
  · intro z _ hz
    simp only [onQubit, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro hcond
    apply hz
    rw [Finset.mem_image]
    refine ⟨z i, Finset.mem_univ _, ?_⟩
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
    · rw [Function.update_of_ne hk]
      exact hcond k hk

lemma mul_onQubit_apply {n : ℕ} (i : Fin n) (V : Matrix (Fin 2) (Fin 2) ℂ) (M : QubitMatrix n)
    (x y : Fin n → Fin 2) :
    (M * onQubit i V) x y = ∑ b : Fin 2, M x (Function.update y i b) * V b (y i) := by
  rw [Matrix.mul_apply]
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ a' ∈ (Finset.univ : Finset (Fin 2)),
      Function.update y i a = Function.update y i a' → a = a' := by
    intro a _ a' _ h
    have := congrFun h i
    simpa using this
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image (fun a : Fin 2 => Function.update y i a))), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [onQubit, Matrix.of_apply, Function.update_self]
    rw [if_pos]
    intro k hk
    rw [Function.update_of_ne hk]
  · intro z _ hz
    simp only [onQubit, Matrix.of_apply]
    rw [if_neg, mul_zero]
    intro hcond
    apply hz
    rw [Finset.mem_image]
    refine ⟨z i, Finset.mem_univ _, ?_⟩
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
    · rw [Function.update_of_ne hk]
      exact (hcond k hk).symm

/-- The coefficients of the channel: `E(ρ)_{cd}` (bits of qubit `i`) in terms of `ρ_{ab}`. -/
noncomputable def Kc (p : Fin 4 → ℝ) (c d a b : Fin 2) : ℂ :=
  (p 0 : ℂ) * (if c = a ∧ b = d then 1 else 0) + (p 1 : ℂ) * (pauliX c a * pauliX b d)
    + (p 2 : ℂ) * (pauliY c a * pauliY b d) + (p 3 : ℂ) * (pauliZ c a * pauliZ b d)

lemma conj_apply' {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) (ρ : QubitMatrix n)
    (x y : Fin n → Fin 2) :
    (onQubit i U * ρ * onQubit i U) x y = ∑ a : Fin 2, ∑ b : Fin 2,
      (U (x i) a * U b (y i)) * ρ (Function.update x i a) (Function.update y i b) := by
  rw [mul_onQubit_apply]
  simp only [onQubit_mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma pauliChannel_apply {n : ℕ} (p : Fin 4 → ℝ) (i : Fin n) (ρ : QubitMatrix n)
    (x y : Fin n → Fin 2) :
    pauliChannel p i ρ x y = ∑ a : Fin 2, ∑ b : Fin 2,
      Kc p (x i) (y i) a b * ρ (Function.update x i a) (Function.update y i b) := by
  have h0 : ρ x y = ∑ a : Fin 2, ∑ b : Fin 2,
      (if x i = a ∧ b = y i then (1 : ℂ) else 0) * ρ (Function.update x i a) (Function.update y i b) := by
    rw [Finset.sum_eq_single (x i)]
    · rw [Finset.sum_eq_single (y i)]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb h.2), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun h => ha h.1.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [pauliChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conj_apply']
  rw [h0]
  simp only [Kc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring


lemma onQubit_conjTranspose {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (onQubit i U)ᴴ = onQubit i Uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onQubit, Matrix.of_apply]
  by_cases h : ∀ k, k ≠ i → y k = x k
  · have h' : ∀ k, k ≠ i → x k = y k := fun k hk => (h k hk).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ k, k ≠ i → x k = y k := fun h2 => h (fun k hk => (h2 k hk).symm)
    rw [if_neg h, if_neg h', star_zero]

lemma onQubit_mul {n : ℕ} (i : Fin n) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i U * onQubit i V = onQubit i (U * V) := by
  ext x y
  rw [onQubit_mul_apply]
  simp only [onQubit, Matrix.of_apply, Matrix.mul_apply, Function.update_self]
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [if_pos h]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [if_pos]
    intro k hk
    rw [Function.update_of_ne hk]
    exact h k hk
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg, mul_zero]
    intro h2
    apply h
    intro k hk
    have := h2 k hk
    rwa [Function.update_of_ne hk] at this

lemma onQubit_one {n : ℕ} (i : Fin n) : onQubit i (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [onQubit, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    by_cases h : ∀ k, k ≠ i → x k = y k
    · rw [if_pos h, if_neg]
      intro hi
      apply hxy
      funext k
      by_cases hk : k = i
      · subst hk
        exact hi
      · exact h k hk
    · rw [if_neg h]

lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_herm : pauliXᴴ = pauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX]

lemma pauliY_herm : pauliYᴴ = pauliY := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliY]

lemma pauliZ_herm : pauliZᴴ = pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliZ]

lemma conj_psd {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ = U)
    (ρ : QubitMatrix n) (hρ : ρ.PosSemidef) : (onQubit i U * ρ * onQubit i U).PosSemidef := by
  have h := hρ.mul_mul_conjTranspose_same (onQubit i U)
  rwa [onQubit_conjTranspose, hU] at h

lemma conj_trace {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * U = 1)
    (ρ : QubitMatrix n) : (onQubit i U * ρ * onQubit i U).trace = ρ.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, onQubit_mul, hU, onQubit_one, Matrix.one_mul]

lemma pauliChannel_density {n : ℕ} (p : Fin 4 → ℝ) (hp_nonneg : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k, p k = 1) (i : Fin n) (ρ : QubitMatrix n) (hρ : IsDensity ρ) :
    IsDensity (pauliChannel p i ρ) := by
  have hpc : ∀ k, (0 : ℂ) ≤ (p k : ℂ) := fun k => Complex.zero_le_real.mpr (hp_nonneg k)
  refine ⟨?_, ?_⟩
  · unfold pauliChannel
    refine ((((hρ.1.smul (hpc 0)).add ?_).add ?_).add ?_)
    · exact (conj_psd i pauliX pauliX_herm ρ hρ.1).smul (hpc 1)
    · exact (conj_psd i pauliY pauliY_herm ρ hρ.1).smul (hpc 2)
    · exact (conj_psd i pauliZ pauliZ_herm ρ hρ.1).smul (hpc 3)
  · unfold pauliChannel
    simp only [Matrix.trace_add, Matrix.trace_smul, conj_trace i _ pauliX_sq,
      conj_trace i _ pauliY_sq, conj_trace i _ pauliZ_sq, hρ.2, smul_eq_mul, mul_one]
    rw [Fin.sum_univ_four] at hp_sum
    exact_mod_cast hp_sum

/-- `u^c` for a bit `c`. -/
def pw (u : ℂ) (c : Fin 2) : ℂ := if c = 1 then u else 1

lemma mono_split {n : ℕ} (i : Fin n) (s : Fin n → ℂ) (x : Fin n → Fin 2) :
    mono s x = pw (s i) (x i) * mono (Function.update s i 1) x := by
  unfold mono pw
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i
    (fun a => if x a = 1 then Function.update s i 1 a else 1)]
  simp only [Function.update_self]
  have h1 : (if x i = 1 then (1 : ℂ) else 1) = 1 := by split_ifs <;> rfl
  rw [h1, one_mul]
  congr 1
  refine Finset.prod_congr rfl (fun k hk => ?_)
  have hki : k ≠ i := by simpa using hk
  rw [Function.update_of_ne hki]

lemma mono_update {n : ℕ} (i : Fin n) (s : Fin n → ℂ) (x : Fin n → Fin 2) (a : Fin 2) :
    mono (Function.update s i 1) (Function.update x i a) = mono (Function.update s i 1) x := by
  unfold mono
  refine Finset.prod_congr rfl (fun k _ => ?_)
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self]
    split_ifs <;> rfl
  · rw [Function.update_of_ne hk a x]

lemma reindex {n : ℕ} (i : Fin n) (a : Fin 2) (F : Fin 2 → (Fin n → Fin 2) → ℂ) :
    ∑ x : Fin n → Fin 2, F (x i) (Function.update x i a) =
      ∑ c : Fin 2, ∑ x' ∈ Finset.univ.filter (fun x' : Fin n → Fin 2 => x' i = a), F c x' := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x : Fin n → Fin 2 => x i)]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  apply Finset.sum_nbij' (fun x => Function.update x i a) (fun x' => Function.update x' i c)
  · intro x _
    simp
  · intro x' _
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    funext k
    by_cases hk : k = i
    · subst hk
      simp [hx]
    · simp [Function.update_of_ne hk]
  · intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    funext k
    by_cases hk : k = i
    · subst hk
      simp [hx']
    · simp [Function.update_of_ne hk]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]

/-- The `(a,b)` block of the generating function of `ρ'` in the variables other than the
row/column variables of qubit `i`. -/
noncomputable def gblk {n : ℕ} (i : Fin n) (ρ' : QubitMatrix n) (a b : Fin 2) (s t : Fin n → ℂ) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 => x i = a),
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin 2 => y i = b),
      ρ' x y * (mono (Function.update s i 1) x * mono (Function.update t i 1) y)

/-- The generating polynomial of the channel's coefficients for fixed input bits `(a,b)`. -/
noncomputable def kap (p : Fin 4 → ℝ) (a b : Fin 2) (u v : ℂ) : ℂ :=
  ∑ c : Fin 2, ∑ d : Fin 2, Kc p c d a b * (pw u c * pw v d)

lemma decompE {n : ℕ} (p : Fin 4 → ℝ) (i : Fin n) (ρ' : QubitMatrix n) (s t : Fin n → ℂ) :
    genPoly (opTensor (pauliChannel p i ρ')) (Fin.append s t) =
      ∑ a : Fin 2, ∑ b : Fin 2, kap p a b (s i) (t i) * gblk i ρ' a b s t := by
  rw [genPoly_opTensor_append]
  set H : Fin 2 → Fin 2 → Fin 2 → (Fin n → Fin 2) → Fin 2 → (Fin n → Fin 2) → ℂ :=
    fun a b c x' d y' => Kc p c d a b * (pw (s i) c * pw (t i) d) *
      (ρ' x' y' * (mono (Function.update s i 1) x' * mono (Function.update t i 1) y')) with hH
  have hA : ∀ x y : Fin n → Fin 2, pauliChannel p i ρ' x y * (mono s x * mono t y) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        H a b (x i) (Function.update x i a) (y i) (Function.update y i b) := by
    intro x y
    rw [pauliChannel_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hH]
    simp only
    rw [mono_split i s x, mono_split i t y, mono_update i s x a, mono_update i t y b]
    ring
  simp only [hA]
  -- move the sums over `a, b` outside
  have hB : ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
      H a b (x i) (Function.update x i a) (y i) (Function.update y i b) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
        H a b (x i) (Function.update x i a) (y i) (Function.update y i b) := by
    calc ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
          H a b (x i) (Function.update x i a) (y i) (Function.update y i b)
        = ∑ x : Fin n → Fin 2, ∑ a : Fin 2, ∑ y : Fin n → Fin 2, ∑ b : Fin 2,
          H a b (x i) (Function.update x i a) (y i) (Function.update y i b) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ a : Fin 2, ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2, ∑ b : Fin 2,
          H a b (x i) (Function.update x i a) (y i) (Function.update y i b) := Finset.sum_comm
      _ = ∑ a : Fin 2, ∑ x : Fin n → Fin 2, ∑ b : Fin 2, ∑ y : Fin n → Fin 2,
          H a b (x i) (Function.update x i a) (y i) (Function.update y i b) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
      _ = ∑ a : Fin 2, ∑ b : Fin 2, ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
          H a b (x i) (Function.update x i a) (y i) (Function.update y i b) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  rw [hB]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  -- reindex both sums
  have hC : ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
      H a b (x i) (Function.update x i a) (y i) (Function.update y i b) =
      ∑ c : Fin 2, ∑ x' ∈ Finset.univ.filter (fun x' : Fin n → Fin 2 => x' i = a),
        ∑ d : Fin 2, ∑ y' ∈ Finset.univ.filter (fun y' : Fin n → Fin 2 => y' i = b),
          H a b c x' d y' := by
    rw [reindex i a (fun c x' => ∑ y : Fin n → Fin 2, H a b c x' (y i) (Function.update y i b))]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun x' _ => ?_))
    exact reindex i b (fun d y' => H a b c x' d y')
  rw [hC, kap, gblk, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.mul_sum]

lemma decompRho {n : ℕ} (i : Fin n) (ρ' : QubitMatrix n) (s t : Fin n → ℂ) (σ τ : ℂ) :
    genPoly (opTensor ρ') (Fin.append (Function.update s i σ) (Function.update t i τ)) =
      ∑ a : Fin 2, ∑ b : Fin 2, (pw σ a * pw τ b) * gblk i ρ' a b s t := by
  rw [genPoly_opTensor_append]
  have hs : Function.update (Function.update s i σ) i 1 = Function.update s i 1 := by simp
  have ht : Function.update (Function.update t i τ) i 1 = Function.update t i 1 := by simp
  have h1 : ∀ x y : Fin n → Fin 2, ρ' x y * (mono (Function.update s i σ) x *
      mono (Function.update t i τ) y) = (pw σ (x i) * pw τ (y i)) *
        (ρ' x y * (mono (Function.update s i 1) x * mono (Function.update t i 1) y)) := by
    intro x y
    rw [mono_split i (Function.update s i σ) x, mono_split i (Function.update t i τ) y, hs, ht]
    simp only [Function.update_self]
    ring
  simp only [h1]
  rw [← Finset.sum_fiberwise Finset.univ (fun x : Fin n → Fin 2 => x i)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h2 : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 => x i = a),
      ∑ y : Fin n → Fin 2, (pw σ (x i) * pw τ (y i)) *
        (ρ' x y * (mono (Function.update s i 1) x * mono (Function.update t i 1) y)) =
      ∑ b : Fin 2, ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin 2 => y i = b),
        (pw σ a * pw τ b) *
          (ρ' x y * (mono (Function.update s i 1) x * mono (Function.update t i 1) y)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← Finset.sum_fiberwise Finset.univ (fun y : Fin n → Fin 2 => y i)]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun y hy => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [hx, hy]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold gblk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]

/-- The Choi tensor of the Pauli channel (indices: output row, output column, input row, input
column bit of the qubit). -/
noncomputable def CT (p : Fin 4 → ℝ) : Tensor 4 := fun x => Kc p (x 0) (x 1) (x 2) (x 3)

def quadEquiv : Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ (Fin 4 → Fin 2) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv q := by
    rcases q with ⟨c, d, a, b⟩
    rfl
  right_inv x := by
    funext j
    fin_cases j <;> rfl

lemma sum4 (F : (Fin 4 → Fin 2) → ℂ) :
    ∑ x, F x = ∑ c : Fin 2, ∑ d : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, F ![c, d, a, b] := by
  rw [← quadEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Fintype.sum_prod_type]
  rfl

lemma sum4r (F : (Fin 4 → Fin 2) → ℝ) :
    ∑ x, F x = ∑ c : Fin 2, ∑ d : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, F ![c, d, a, b] := by
  rw [← quadEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Fintype.sum_prod_type]
  rfl

lemma choiPoly (p : Fin 4 → ℝ) (u v σ τ : ℂ) :
    genPoly (CT p) ![u, v, σ, τ] =
      ∑ a : Fin 2, ∑ b : Fin 2, kap p a b u v * (pw σ a * pw τ b) := by
  unfold genPoly
  rw [sum4]
  simp only [CT, kap, pw, Fin.prod_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  simp
  ring

/-- The sign `(-1)^c` of a bit. -/
def sg (c : Fin 2) : ℝ := if c = 0 then 1 else -1

/-- The real coefficients of the Pauli channel. -/
noncomputable def Kr (p : Fin 4 → ℝ) (c d a b : Fin 2) : ℝ :=
  if c = a ∧ b = d then p 0 + p 3 * (sg c * sg d)
  else if c ≠ a ∧ b ≠ d then p 1 + p 2 * (sg c * sg d) else 0

lemma Kc_eq (p : Fin 4 → ℝ) (c d a b : Fin 2) : Kc p c d a b = (Kr p c d a b : ℂ) := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [Kc, Kr, sg, pauliX, pauliY, pauliZ]

lemma genPoly2 (φ : Fin 2 → Fin 2 → ℂ) (z : Fin 2 → ℂ) :
    genPoly (fun X : Fin 2 → Fin 2 => φ (X 0) (X 1)) z =
      ∑ a : Fin 2, ∑ b : Fin 2, φ a b * (pw (z 0) a * pw (z 1) b) := by
  unfold genPoly
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, pw]
  simp

lemma sum2diag (φ : Fin 2 → Fin 2 → ℂ) :
    ∑ X : Fin 2 → Fin 2, φ (X 0) (X 1) = ∑ a : Fin 2, ∑ b : Fin 2, φ a b := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp

lemma flipBits_apply' {n : ℕ} (x : Fin n → Fin 2) (j : Fin n) :
    flipBits x j = if x j = 0 then 1 else 0 := rfl

lemma CT_LY (p : Fin 4 → ℝ) (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hp : max (p 1) (p 2) ≤ min (p 0) (p 3)) : IsLY 1 (CT p) := by
  have h03 : 0 < p 0 + p 3 := by
    rcases lt_or_eq_of_le (add_nonneg (hp_nonneg 0) (hp_nonneg 3)) with h | h
    · exact h
    · exfalso
      have h0 : p 0 = 0 := by linarith [hp_nonneg 0, hp_nonneg 3]
      have h3 : p 3 = 0 := by linarith [hp_nonneg 0, hp_nonneg 3]
      have hm : min (p 0) (p 3) = 0 := by rw [h0, h3, min_self]
      have h1 : p 1 ≤ 0 := le_trans (le_max_left _ _) (hm ▸ hp)
      have h2 : p 2 ≤ 0 := le_trans (le_max_right _ _) (hm ▸ hp)
      rw [Fin.sum_univ_four] at hp_sum
      linarith [hp_nonneg 1, hp_nonneg 2]
  have hCT0 : CT p 0 = ((p 0 + p 3 : ℝ) : ℂ) := by
    simp [CT, Kc_eq, Kr, sg]
  apply LeeYangTensors.theorem_2 (CT p) _ 1 (Or.inl rfl)
  · intro x
    simp only [CT, flipBits_apply', Kc_eq, one_mul, Complex.conj_ofReal]
    congr 1
    generalize x 0 = c
    generalize x 1 = d
    generalize x 2 = a
    generalize x 3 = b
    fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;> simp [Kr, sg]
  · rw [hCT0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h03, sum4r]
    simp only [CT, Kc_eq, Complex.norm_real, Real.norm_eq_abs, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    simp [Kr, sg]
    have hmax1 : p 1 ≤ p 0 := le_trans (le_max_left _ _) (le_trans hp (min_le_left _ _))
    have hmax2 : p 2 ≤ p 0 := le_trans (le_max_right _ _) (le_trans hp (min_le_left _ _))
    have hmax3 : p 1 ≤ p 3 := le_trans (le_max_left _ _) (le_trans hp (min_le_right _ _))
    have hmax4 : p 2 ≤ p 3 := le_trans (le_max_right _ _) (le_trans hp (min_le_right _ _))
    have h1 := hp_nonneg 1
    have h2 := hp_nonneg 2
    have e03 : |p 0 + p 3| = p 0 + p 3 := abs_of_nonneg (by linarith [hp_nonneg 0, hp_nonneg 3])
    have e12 : |p 1 + p 2| = p 1 + p 2 := abs_of_nonneg (by linarith)
    rcases abs_cases (p 0 + -p 3) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases (p 1 + -p 2) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      · rw [ha, hb]
        try simp only [e03, e12]
        linarith
  · intro h0
    have := congrFun h0 0
    rw [hCT0, Pi.zero_apply] at this
    have h' : p 0 + p 3 = 0 := by exact_mod_cast this
    linarith

theorem channel_LY {n : ℕ} (p : Fin 4 → ℝ) (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hp : max (p 1) (p 2) ≤ min (p 0) (p 3)) (i : Fin n) (ρ : QubitMatrix n)
    (hρLY : IsLY 1 (opTensor ρ)) (hE : pauliChannel p i ρ ≠ 0) :
    IsLY 1 (opTensor (pauliChannel p i ρ)) := by
  have hCT := CT_LY p hp_nonneg hp_sum hp
  -- the deformed inputs `ρ_σ = D_σ^{⊗n} ρ D_σ^{⊗n}`
  let c : ℝ → (Fin n → Fin 2) → ℂ := fun σ x => ∏ a, if x a = 1 then (σ : ℂ) else 1
  let ρs : ℝ → QubitMatrix n := fun σ => Matrix.of fun x y => c σ x * ρ x y * c σ y
  have hopT : ∀ σ, opTensor (ρs σ) = shrink (σ : ℂ) (opTensor ρ) := by
    intro σ
    funext X
    simp only [opTensor, ρs, c, shrink, Matrix.of_apply]
    rw [Fin.prod_univ_add]
    ring
  -- each `E(ρ_σ)`, `0 < σ < 1`, lies in `LY(1)`
  have hLYs : ∀ σ : ℝ, 0 < σ → σ < 1 →
      IsLYn (fun _ => (1 : ℝ)) (opTensor (pauliChannel p i (ρs σ))) := by
    intro σ hσ0 hσ1
    refine ⟨fun _ => one_pos, ?_⟩
    intro Z hZ
    rw [append_split Z, decompE]
    set S : Fin n → ℂ := fun j => Z (Fin.castAdd n j) with hSdef
    set T : Fin n → ℂ := fun j => Z (Fin.natAdd n j) with hTdef
    have hS : ∀ j, ‖S j‖ < 1 := fun j => hZ _
    have hT : ∀ j, ‖T j‖ < 1 := fun j => hZ _
    rw [← sum2diag (fun a b => kap p a b (S i) (T i) * gblk i (ρs σ) a b S T)]
    apply full_contract 2 (fun X Y => kap p (X 0) (X 1) (S i) (T i) *
      gblk i (ρs σ) (Y 0) (Y 1) S T) 1 (1 / σ) one_pos (by positivity)
      (by rw [one_mul, lt_div_iff₀ hσ0, one_mul]; exact hσ1)
    intro z w hz hw
    unfold G2
    have hfac : genPoly (fun X : Fin 2 → Fin 2 => genPoly (fun Y : Fin 2 → Fin 2 =>
        kap p (X 0) (X 1) (S i) (T i) * gblk i (ρs σ) (Y 0) (Y 1) S T) w) z =
        genPoly (CT p) ![S i, T i, z 0, z 1] *
          genPoly (opTensor (ρs σ)) (Fin.append (Function.update S i (w 0))
            (Function.update T i (w 1))) := by
      rw [choiPoly, decompRho]
      have h1 : (fun X : Fin 2 → Fin 2 => genPoly (fun Y : Fin 2 → Fin 2 =>
          kap p (X 0) (X 1) (S i) (T i) * gblk i (ρs σ) (Y 0) (Y 1) S T) w) =
          fun X : Fin 2 → Fin 2 => kap p (X 0) (X 1) (S i) (T i) *
            genPoly (fun Y : Fin 2 → Fin 2 => gblk i (ρs σ) (Y 0) (Y 1) S T) w := by
        funext X
        exact genPoly_const_mul _ (fun Y : Fin 2 → Fin 2 => gblk i (ρs σ) (Y 0) (Y 1) S T) w
      rw [h1]
      have h2 : genPoly (fun X : Fin 2 → Fin 2 => kap p (X 0) (X 1) (S i) (T i) *
          genPoly (fun Y : Fin 2 → Fin 2 => gblk i (ρs σ) (Y 0) (Y 1) S T) w) z =
          genPoly (fun X : Fin 2 → Fin 2 => kap p (X 0) (X 1) (S i) (T i)) z *
            genPoly (fun Y : Fin 2 → Fin 2 => gblk i (ρs σ) (Y 0) (Y 1) S T) w := by
        unfold genPoly
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun X _ => ?_)
        ring
      rw [h2, genPoly2 (fun a b => kap p a b (S i) (T i)),
        genPoly2 (fun a b => gblk i (ρs σ) a b S T)]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    rw [hfac]
    apply mul_ne_zero
    · apply hCT.2.2
      intro j
      fin_cases j
      · simpa using hS i
      · simpa using hT i
      · simpa using hz 0
      · simpa using hz 1
    · rw [hopT, genPoly_shrink]
      apply hρLY.2.2
      intro k
      have hσn : ‖(σ : ℂ)‖ = σ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0]
      have hcoord : ∀ (V : Fin n → ℂ) (hV : ∀ j, ‖V j‖ < 1) (ω : ℂ) (hω : ‖ω‖ < 1 / σ) (j : Fin n),
          ‖(σ : ℂ) * Function.update V i ω j‖ < 1 := by
        intro V hV ω hω j
        rw [norm_mul, hσn]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          rw [lt_div_iff₀ hσ0] at hω
          linarith
        · rw [Function.update_of_ne hj]
          have := hV j
          nlinarith [norm_nonneg (V j)]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · show ‖(σ : ℂ) * Fin.append (Function.update S i (w 0)) (Function.update T i (w 1))
          (Fin.castAdd n j)‖ < 1
        rw [Fin.append_left]
        exact hcoord S hS (w 0) (hw 0) j
      · show ‖(σ : ℂ) * Fin.append (Function.update S i (w 0)) (Function.update T i (w 1))
          (Fin.natAdd n j)‖ < 1
        rw [Fin.append_right]
        exact hcoord T hT (w 1) (hw 1) j
  -- pass to the limit `σ → 1`
  have hcont : ∀ X : Fin (n + n) → Fin 2,
      Continuous (fun σ : ℝ => opTensor (pauliChannel p i (ρs σ)) X) := by
    intro X
    simp only [opTensor, pauliChannel_apply, ρs, Matrix.of_apply, c]
    apply continuous_finsetSum
    intro a _
    apply continuous_finsetSum
    intro b _
    apply Continuous.mul continuous_const
    apply Continuous.mul _ ((continuous_prod_ite _).comp Complex.continuous_ofReal)
    exact ((continuous_prod_ite _).comp Complex.continuous_ofReal).mul continuous_const
  have hρs1 : ρs 1 = ρ := by
    ext x y
    simp [ρs, c]
  set σs : ℕ → ℝ := fun m => (m : ℝ) / ((m : ℝ) + 1) with hσs
  have hσlim : Tendsto σs atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
  have hlim : ∀ X, Tendsto (fun m => opTensor (pauliChannel p i (ρs (σs m))) X) atTop
      (𝓝 (opTensor (pauliChannel p i ρ) X)) := by
    intro X
    have h := ((hcont X).tendsto 1).comp hσlim
    rw [hρs1] at h
    exact h
  have hLYm : ∀ m, 1 ≤ m → IsLYn (fun _ => (1 : ℝ)) (opTensor (pauliChannel p i (ρs (σs m)))) := by
    intro m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    apply hLYs
    · simp only [hσs]
      positivity
    · simp only [hσs]
      rw [div_lt_one (by positivity)]
      linarith
  have hne : opTensor (pauliChannel p i ρ) ≠ 0 := by
    intro h0
    apply hE
    ext x y
    have := congrFun h0 (Fin.append x y)
    simp only [opTensor, Fin.append_left, Fin.append_right, Pi.zero_apply] at this
    simpa using this
  have hn : 1 ≤ n + n := by
    have := i.pos
    omega
  exact ⟨one_pos, LeeYangTensors.corollary_1 hn (fun _ => 1) _ _ hlim hLYm hne⟩

end LYT3





open LYT3 in
theorem solution {n : ℕ} (ρ : QubitMatrix n) (hρ : IsDensity ρ) (hLY : IsLY 1 (opTensor ρ))
    (i : Fin n) (p : Fin 4 → ℝ) (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hp : max (p 1) (p 2) ≤ min (p 0) (p 3)) :
    IsDensity (pauliChannel p i ρ) ∧ IsLY 1 (opTensor (pauliChannel p i ρ)) := by
  have hD := pauliChannel_density p hp_nonneg hp_sum i ρ hρ
  refine ⟨hD, channel_LY p hp_nonneg hp_sum hp i ρ hLY ?_⟩
  intro h0
  have h1 := hD.2
  rw [h0, Matrix.trace_zero] at h1
  exact zero_ne_one h1
