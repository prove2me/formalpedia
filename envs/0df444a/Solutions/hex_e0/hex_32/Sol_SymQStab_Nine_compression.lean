-- Prove2me | solution 1 for SymQStab.Nine.compression
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:44:21.728942+00:00
-- url     : https://prove2.me/submissions/e790b2b8-655b-4a3f-962d-7b624142c0f4

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private def shift {N : ℕ} (j : Fin N) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  if x j then max (f (Function.update x j true)) (f (Function.update x j false))
  else min (f (Function.update x j true)) (f (Function.update x j false))

private lemma shift_boolean {N : ℕ} (j : Fin N) {f : (Fin N → Bool) → ℝ} (hf : IsBoolean f) :
    IsBoolean (shift j f) := by
  intro x
  unfold shift
  split_ifs
  · rcases le_total (f (Function.update x j true)) (f (Function.update x j false)) with h | h
    · rw [max_eq_right h]; exact hf _
    · rw [max_eq_left h]; exact hf _
  · rcases le_total (f (Function.update x j true)) (f (Function.update x j false)) with h | h
    · rw [min_eq_left h]; exact hf _
    · rw [min_eq_right h]; exact hf _

private lemma update_idem {N : ℕ} (x : Fin N → Bool) (j : Fin N) (b₁ b₂ : Bool) :
    Function.update (Function.update x j b₁) j b₂ = Function.update x j b₂ := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

private lemma sum_bool_split {N : ℕ} (j : Fin N) (F : (Fin N → Bool) → ℝ) :
    ∑ x : Fin N → Bool, F x =
      ∑ x ∈ Finset.univ.filter (fun y : Fin N → Bool => y j = false),
        (F (Function.update x j true) + F (Function.update x j false)) := by
  let S₀ := Finset.univ.filter (fun y : Fin N → Bool => y j = false)
  let S₁ := Finset.univ.filter (fun y : Fin N → Bool => y j = true)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S₀, S₁, Finset.mem_filter] at hx0 hx1
    rw [hx0.2] at hx1
    exact Bool.false_ne_true hx1.2
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x j <;> simp
  have hsum_split : ∑ x : Fin N → Bool, F x = ∑ x ∈ S₀, F x + ∑ x ∈ S₁, F x := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsum_split]
  have hS0 : ∑ x ∈ S₀, F x = ∑ x ∈ S₀, F (Function.update x j false) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxj : x j = false := (Finset.mem_filter.mp hx).2
    have hupd : Function.update x j false = x := by
      ext i; by_cases hi : i = j <;> simp [hi, hxj]
    rw [hupd]
  have hS1 : ∑ x ∈ S₁, F x = ∑ x ∈ S₀, F (Function.update x j true) := by
    refine Finset.sum_bij (fun x _ => Function.update x j false) ?_ ?_ ?_ ?_
    · intro x _; simp [S₀]
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁t : x₁ j = true := (Finset.mem_filter.mp hx₁).2
      have hx₂t : x₂ j = true := (Finset.mem_filter.mp hx₂).2
      ext i
      by_cases hi : i = j
      · subst hi; rw [hx₁t, hx₂t]
      · have := congr_fun heq i; simpa [hi] using this
    · intro y hy
      refine ⟨Function.update y j true, by simp [S₀, S₁], ?_⟩
      have hyf : y j = false := (Finset.mem_filter.mp hy).2
      ext i; by_cases hi : i = j <;> simp [hi, hyf]
    · intro x hx
      have hxt : x j = true := (Finset.mem_filter.mp hx).2
      have hupd : Function.update (Function.update x j false) j true = x := by
        ext i; by_cases hi : i = j <;> simp [hi, hxt]
      rw [hupd]
  rw [hS0, hS1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma shift_balanced {N : ℕ} (j : Fin N) {f : (Fin N → Bool) → ℝ} (hf : IsBalanced f) :
    IsBalanced (shift j f) := by
  unfold IsBalanced at hf ⊢
  rw [sum_bool_split j (shift j f), ← hf, sum_bool_split j f]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold shift
  simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, update_idem]
  exact max_add_min _ _

private lemma shift_mono_j {N : ℕ} (j : Fin N) (f : (Fin N → Bool) → ℝ)
    (x y : Fin N → Bool) (hxy : ∀ i, x i ≤ y i) (heq : ∀ i, i ≠ j → x i = y i) :
    shift j f x ≤ shift j f y := by
  have hupdT : Function.update x j true = Function.update y j true := by
    ext i; by_cases hi : i = j
    · subst hi; simp
    · simp [hi, heq i hi]
  have hupdF : Function.update x j false = Function.update y j false := by
    ext i; by_cases hi : i = j
    · subst hi; simp
    · simp [hi, heq i hi]
  unfold shift
  rw [hupdT, hupdF]
  cases hx : x j <;> cases hy : y j
  · simp
  · simp [min_le_max]
  · have := hxy j; rw [hx, hy] at this; exact absurd this (by decide)
  · simp

private lemma shift_preserves_mono {N : ℕ} (j k : Fin N) (hkj : k ≠ j)
    {f : (Fin N → Bool) → ℝ}
    (hmono : ∀ x y : Fin N → Bool, (∀ i, x i ≤ y i) → (∀ i, i ≠ k → x i = y i) → f x ≤ f y) :
    ∀ x y : Fin N → Bool, (∀ i, x i ≤ y i) → (∀ i, i ≠ k → x i = y i) → shift j f x ≤ shift j f y := by
  intro x y hxy heq
  have hxj : x j = y j := heq j hkj.symm
  have hT : f (Function.update x j true) ≤ f (Function.update y j true) := by
    refine hmono _ _ (fun i => ?_) (fun i hi => ?_)
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hxy i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, heq i hi]
  have hF : f (Function.update x j false) ≤ f (Function.update y j false) := by
    refine hmono _ _ (fun i => ?_) (fun i hi => ?_)
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hxy i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, heq i hi]
  unfold shift
  rw [hxj]
  cases y j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact min_le_min hT hF
  · simp only [↓reduceIte]
    exact max_le_max hT hF

private noncomputable def kernelExcept {N : ℕ} (j : Fin N) (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

private lemma kernelExcept_nonneg {N : ℕ} (j : Fin N) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x y : Fin N → Bool) : 0 ≤ kernelExcept j ρ x y := by
  unfold kernelExcept
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

private lemma kernelExcept_pos {N : ℕ} (j : Fin N) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (x y : Fin N → Bool) : 0 < kernelExcept j ρ x y := by
  unfold kernelExcept
  refine Finset.prod_pos fun i _ => ?_
  split_ifs <;> linarith

private lemma noiseKernel_split {N : ℕ} (j : Fin N) (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y =
      (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * kernelExcept j ρ x y := by
  unfold noiseKernel kernelExcept
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]

private lemma kernelExcept_update_right {N : ℕ} (j : Fin N) (ρ : ℝ) (x y : Fin N → Bool) (b : Bool) :
    kernelExcept j ρ x (Function.update y j b) = kernelExcept j ρ x y := by
  unfold kernelExcept
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  simp [hij]

private lemma kernelExcept_update_left {N : ℕ} (j : Fin N) (ρ : ℝ) (x y : Fin N → Bool) (b : Bool) :
    kernelExcept j ρ (Function.update x j b) y = kernelExcept j ρ x y := by
  unfold kernelExcept
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  simp [hij]

private lemma noiseOp_decomp {N : ℕ} (j : Fin N) (ρ : ℝ) (h : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ h x =
      (∑ y ∈ Finset.univ.filter (fun z : Fin N → Bool => z j = false),
        kernelExcept j ρ x y * ((h (Function.update y j true) + h (Function.update y j false)) / 2)) +
      (if x j then (1 : ℝ) else -1) *
        (ρ * ∑ y ∈ Finset.univ.filter (fun z : Fin N → Bool => z j = false),
          kernelExcept j ρ x y * ((h (Function.update y j true) - h (Function.update y j false)) / 2)) := by
  unfold noiseOp
  rw [sum_bool_split j]
  have hterm : ∀ y ∈ Finset.univ.filter (fun z : Fin N → Bool => z j = false),
      noiseKernel ρ x (Function.update y j true) * h (Function.update y j true) +
      noiseKernel ρ x (Function.update y j false) * h (Function.update y j false) =
      kernelExcept j ρ x y * ((h (Function.update y j true) + h (Function.update y j false)) / 2) +
      (if x j then (1 : ℝ) else -1) * ρ *
        (kernelExcept j ρ x y * ((h (Function.update y j true) - h (Function.update y j false)) / 2)) := by
    intro y _
    rw [noiseKernel_split j ρ x (Function.update y j true),
        noiseKernel_split j ρ x (Function.update y j false),
        kernelExcept_update_right, kernelExcept_update_right]
    simp only [Function.update_self]
    cases x j <;> simp <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma F9_pair_mono {a b b' : ℝ} (hbb' : |b| ≤ b') :
    F9 (a + b) + F9 (a - b) ≤ F9 (a + b') + F9 (a - b') := by
  have hb2 : b ^ 2 ≤ b' ^ 2 := by
    have : |b| ^ 2 ≤ b' ^ 2 := sq_le_sq' (by linarith [abs_nonneg b]) hbb'
    simpa [sq_abs] using this
  have hb4 : b ^ 4 ≤ b' ^ 4 := by
    calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ ≤ (b' ^ 2) ^ 2 := by gcongr
      _ = b' ^ 4 := by ring
  have hb6 : b ^ 6 ≤ b' ^ 6 := by
    calc b ^ 6 = (b ^ 2) ^ 3 := by ring
      _ ≤ (b' ^ 2) ^ 3 := by gcongr
      _ = b' ^ 6 := by ring
  have hb8 : b ^ 8 ≤ b' ^ 8 := by
    calc b ^ 8 = (b ^ 2) ^ 4 := by ring
      _ ≤ (b' ^ 2) ^ 4 := by gcongr
      _ = b' ^ 8 := by ring
  have hid : ∀ x y : ℝ, F9 (x + y) + F9 (x - y) =
      2 * (36 * (x^2 + y^2) +
           126 * (x^4 + 6 * x^2 * y^2 + y^4) +
           84 * (x^6 + 15 * x^4 * y^2 + 15 * x^2 * y^4 + y^6) +
           9 * (x^8 + 28 * x^6 * y^2 + 70 * x^4 * y^4 + 28 * x^2 * y^6 + y^8)) := by
    intro x y; unfold F9; ring
  rw [hid a b, hid a b']
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have ha4 : 0 ≤ a ^ 4 := by positivity
  have ha6 : 0 ≤ a ^ 6 := by positivity
  nlinarith

private lemma F9_pair_eq_imp_abs_eq {a b b' : ℝ} (hbb' : |b| ≤ b')
    (heq : F9 (a + b) + F9 (a - b) = F9 (a + b') + F9 (a - b')) :
    |b| = b' := by
  have hb2 : b ^ 2 ≤ b' ^ 2 := by
    have : |b| ^ 2 ≤ b' ^ 2 := sq_le_sq' (by linarith [abs_nonneg b]) hbb'
    simpa [sq_abs] using this
  have hb4 : b ^ 4 ≤ b' ^ 4 := by
    calc b ^ 4 = (b ^ 2) ^ 2 := by ring
      _ ≤ (b' ^ 2) ^ 2 := by gcongr
      _ = b' ^ 4 := by ring
  have hb6 : b ^ 6 ≤ b' ^ 6 := by
    calc b ^ 6 = (b ^ 2) ^ 3 := by ring
      _ ≤ (b' ^ 2) ^ 3 := by gcongr
      _ = b' ^ 6 := by ring
  have hb8 : b ^ 8 ≤ b' ^ 8 := by
    calc b ^ 8 = (b ^ 2) ^ 4 := by ring
      _ ≤ (b' ^ 2) ^ 4 := by gcongr
      _ = b' ^ 8 := by ring
  have hid : ∀ x y : ℝ, F9 (x + y) + F9 (x - y) =
      2 * (36 * (x^2 + y^2) +
           126 * (x^4 + 6 * x^2 * y^2 + y^4) +
           84 * (x^6 + 15 * x^4 * y^2 + 15 * x^2 * y^4 + y^6) +
           9 * (x^8 + 28 * x^6 * y^2 + 70 * x^4 * y^4 + 28 * x^2 * y^6 + y^8)) := by
    intro x y; unfold F9; ring
  rw [hid a b, hid a b'] at heq
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have ha4 : 0 ≤ a ^ 4 := by positivity
  have ha6 : 0 ≤ a ^ 6 := by positivity
  have hb2_eq : b ^ 2 = b' ^ 2 := by nlinarith
  have hb'_nonneg : 0 ≤ b' := le_trans (abs_nonneg b) hbb'
  rw [← sq_abs b] at hb2_eq
  nlinarith [abs_nonneg b]

private lemma abs_sum_eq_sum_abs_pos {α : Type*} {s : Finset α} {w c : α → ℝ}
    (hw : ∀ y ∈ s, 0 < w y)
    (heq : |∑ y ∈ s, w y * c y| = ∑ y ∈ s, w y * |c y|) :
    (∀ y ∈ s, 0 ≤ c y) ∨ (∀ y ∈ s, c y ≤ 0) := by
  have hsum_nonneg : 0 ≤ ∑ y ∈ s, w y * |c y| :=
    Finset.sum_nonneg fun y hy => mul_nonneg (hw y hy).le (abs_nonneg _)
  rcases le_total 0 (∑ y ∈ s, w y * c y) with hpos | hneg
  · left
    rw [abs_of_nonneg hpos] at heq
    have hdiff : ∑ y ∈ s, (w y * |c y| - w y * c y) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    have hnn : ∀ y ∈ s, 0 ≤ w y * |c y| - w y * c y := fun y hy => by
      have := le_abs_self (c y)
      nlinarith [hw y hy]
    intro y hy
    have hz := Finset.sum_eq_zero_iff_of_nonneg hnn |>.mp hdiff y hy
    have hwy : 0 < w y := hw y hy
    have hcy : |c y| = c y := by nlinarith
    rw [← hcy]; exact abs_nonneg _
  · right
    rw [abs_of_nonpos hneg] at heq
    have hdiff : ∑ y ∈ s, (w y * |c y| + w y * c y) = 0 := by
      rw [Finset.sum_add_distrib, ← heq]; ring
    have hnn : ∀ y ∈ s, 0 ≤ w y * |c y| + w y * c y := fun y hy => by
      have := neg_le_abs (c y)
      nlinarith [hw y hy]
    intro y hy
    have hz := Finset.sum_eq_zero_iff_of_nonneg hnn |>.mp hdiff y hy
    have hwy : 0 < w y := hw y hy
    have hcy : |c y| = -c y := by nlinarith
    linarith [abs_nonneg (c y)]

private lemma shift_step {N : ℕ} (j : Fin N) (f : (Fin N → Bool) → ℝ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ (shift j f) x)) ∧
    (0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp ρ (shift j f) x)) →
      (shift j f = f ∨ shift j f = fun x => f (Function.update x j (!x j)))) := by
  let S₀ := Finset.univ.filter (fun z : Fin N → Bool => z j = false)
  let A : (Fin N → Bool) → ℝ := fun x =>
    ∑ y ∈ S₀, kernelExcept j ρ x y * ((f (Function.update y j true) + f (Function.update y j false)) / 2)
  let B : (Fin N → Bool) → ℝ := fun x =>
    ρ * ∑ y ∈ S₀, kernelExcept j ρ x y * ((f (Function.update y j true) - f (Function.update y j false)) / 2)
  let B' : (Fin N → Bool) → ℝ := fun x =>
    ρ * ∑ y ∈ S₀, kernelExcept j ρ x y * (|f (Function.update y j true) - f (Function.update y j false)| / 2)
  have hA_upd : ∀ x b, A (Function.update x j b) = A x := by
    intro x b; dsimp [A]
    refine Finset.sum_congr rfl fun y _ => by rw [kernelExcept_update_left]
  have hB_upd : ∀ x b, B (Function.update x j b) = B x := by
    intro x b; dsimp [B]; congr 1
    refine Finset.sum_congr rfl fun y _ => by rw [kernelExcept_update_left]
  have hB'_upd : ∀ x b, B' (Function.update x j b) = B' x := by
    intro x b; dsimp [B']; congr 1
    refine Finset.sum_congr rfl fun y _ => by rw [kernelExcept_update_left]
  have hf_op : ∀ x, noiseOp ρ f x = A x + (if x j then 1 else -1) * B x := fun x => noiseOp_decomp j ρ f x
  have hsf_op : ∀ x, noiseOp ρ (shift j f) x = A x + (if x j then 1 else -1) * B' x := by
    intro x
    rw [noiseOp_decomp j ρ (shift j f) x]
    have hadd : ∀ y ∈ S₀,
        (shift j f (Function.update y j true) + shift j f (Function.update y j false)) / 2 =
        (f (Function.update y j true) + f (Function.update y j false)) / 2 := by
      intro y _
      unfold shift
      simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, update_idem]
      rw [max_add_min]
    have hsub : ∀ y ∈ S₀,
        (shift j f (Function.update y j true) - shift j f (Function.update y j false)) / 2 =
        |f (Function.update y j true) - f (Function.update y j false)| / 2 := by
      intro y _
      unfold shift
      simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, update_idem]
      rcases le_total (f (Function.update y j true)) (f (Function.update y j false)) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1
    · refine Finset.sum_congr rfl fun y hy => by rw [hadd y hy]
    · congr 2; refine Finset.sum_congr rfl fun y hy => by rw [hsub y hy]
  have hBB' : ∀ x, |B x| ≤ B' x := by
    intro x
    dsimp [B, B']
    rw [abs_mul, abs_of_nonneg hρ0]
    refine mul_le_mul_of_nonneg_left ?_ hρ0
    calc |∑ y ∈ S₀, kernelExcept j ρ x y * ((f (Function.update y j true) - f (Function.update y j false)) / 2)|
        ≤ ∑ y ∈ S₀, |kernelExcept j ρ x y * ((f (Function.update y j true) - f (Function.update y j false)) / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y ∈ S₀, kernelExcept j ρ x y * (|f (Function.update y j true) - f (Function.update y j false)| / 2) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_div, abs_of_nonneg (kernelExcept_nonneg j hρ0 hρ1 x y), abs_two]
  have hpair : ∀ x ∈ S₀,
      F9 (noiseOp ρ f (Function.update x j true)) + F9 (noiseOp ρ f (Function.update x j false)) ≤
      F9 (noiseOp ρ (shift j f) (Function.update x j true)) + F9 (noiseOp ρ (shift j f) (Function.update x j false)) := by
    intro x _
    rw [hf_op, hf_op, hsf_op, hsf_op]
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    rw [hA_upd, hA_upd, hB_upd, hB_upd, hB'_upd, hB'_upd]
    exact F9_pair_mono (hBB' x)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hle : expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ (shift j f) x)) := by
    unfold expect
    rw [sum_bool_split j (fun x => F9 (noiseOp ρ f x)),
        sum_bool_split j (fun x => F9 (noiseOp ρ (shift j f) x))]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpair) h2N.le
  refine ⟨hle, fun hρ0' hρ1' heq => ?_⟩
  unfold expect at heq
  rw [sum_bool_split j (fun x => F9 (noiseOp ρ f x)),
      sum_bool_split j (fun x => F9 (noiseOp ρ (shift j f) x))] at heq
  have hsum_eq : ∑ x ∈ S₀, (F9 (noiseOp ρ f (Function.update x j true)) + F9 (noiseOp ρ f (Function.update x j false))) =
      ∑ x ∈ S₀, (F9 (noiseOp ρ (shift j f) (Function.update x j true)) + F9 (noiseOp ρ (shift j f) (Function.update x j false))) :=
    (div_left_inj' h2N.ne').mp heq
  have hdiff_zero : ∑ x ∈ S₀,
      ((F9 (noiseOp ρ (shift j f) (Function.update x j true)) + F9 (noiseOp ρ (shift j f) (Function.update x j false))) -
       (F9 (noiseOp ρ f (Function.update x j true)) + F9 (noiseOp ρ f (Function.update x j false)))) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hnn : ∀ x ∈ S₀, 0 ≤
      (F9 (noiseOp ρ (shift j f) (Function.update x j true)) + F9 (noiseOp ρ (shift j f) (Function.update x j false))) -
      (F9 (noiseOp ρ f (Function.update x j true)) + F9 (noiseOp ρ f (Function.update x j false))) :=
    fun x hx => sub_nonneg.mpr (hpair x hx)
  let x₀ : Fin N → Bool := fun _ => false
  have hx₀ : x₀ ∈ S₀ := by simp [S₀, x₀]
  have hx₀_eq := Finset.sum_eq_zero_iff_of_nonneg hnn |>.mp hdiff_zero x₀ hx₀
  have hpair_eq : F9 (A x₀ + B x₀) + F9 (A x₀ - B x₀) = F9 (A x₀ + B' x₀) + F9 (A x₀ - B' x₀) := by
    have h1 := hx₀_eq
    rw [hf_op, hf_op, hsf_op, hsf_op] at h1
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h1
    rw [hA_upd, hA_upd, hB_upd, hB_upd, hB'_upd, hB'_upd] at h1
    simp only [← sub_eq_add_neg] at h1
    linarith
  have hB_eq : |B x₀| = B' x₀ := F9_pair_eq_imp_abs_eq (hBB' x₀) hpair_eq
  have hsum_abs_eq :
      |∑ y ∈ S₀, kernelExcept j ρ x₀ y * (f (Function.update y j true) - f (Function.update y j false))| =
      ∑ y ∈ S₀, kernelExcept j ρ x₀ y * |f (Function.update y j true) - f (Function.update y j false)| := by
    have h1 : B x₀ = (ρ / 2) * ∑ y ∈ S₀, kernelExcept j ρ x₀ y *
        (f (Function.update y j true) - f (Function.update y j false)) := by
      dsimp [B]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have h2 : B' x₀ = (ρ / 2) * ∑ y ∈ S₀, kernelExcept j ρ x₀ y *
        |f (Function.update y j true) - f (Function.update y j false)| := by
      dsimp [B']; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, h2, abs_mul, abs_of_pos (by linarith : 0 < ρ / 2)] at hB_eq
    exact mul_left_cancel₀ (by linarith : ρ / 2 ≠ 0) hB_eq
  have hsign := abs_sum_eq_sum_abs_pos
    (c := fun y => f (Function.update y j true) - f (Function.update y j false))
    (fun y _ => kernelExcept_pos j hρ0' hρ1' x₀ y) hsum_abs_eq
  rcases hsign with hpos | hneg
  · left
    ext x
    let y := Function.update x j false
    have hy : y ∈ S₀ := by simp [S₀, y]
    have hle_y : f (Function.update y j false) ≤ f (Function.update y j true) := sub_nonneg.mp (hpos y hy)
    have hT : Function.update x j true = Function.update y j true := by dsimp [y]; rw [update_idem]
    have hF : Function.update x j false = Function.update y j false := by dsimp [y]; rw [update_idem]
    unfold shift
    rw [hT, hF, max_eq_left hle_y, min_eq_right hle_y]
    cases hx : x j
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hF]; congr 1; ext i; by_cases hi : i = j <;> simp [hi, hx]
    · simp only [↓reduceIte]; rw [← hT]; congr 1; ext i; by_cases hi : i = j <;> simp [hi, hx]
  · right
    ext x
    let y := Function.update x j false
    have hy : y ∈ S₀ := by simp [S₀, y]
    have hle_y : f (Function.update y j true) ≤ f (Function.update y j false) := sub_nonpos.mp (hneg y hy)
    have hT : Function.update x j true = Function.update y j true := by dsimp [y]; rw [update_idem]
    have hF : Function.update x j false = Function.update y j false := by dsimp [y]; rw [update_idem]
    unfold shift
    rw [hT, hF, max_eq_right hle_y, min_eq_left hle_y]
    cases hx : x j
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; rw [← hT]
    · simp only [↓reduceIte, Bool.not_true]; rw [← hF]

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → 0 ≤ ρ → ρ ≤ 1 →
      ∃ g : (Fin N → Bool) → ℝ,
        IsBalanced g ∧ IsBoolean g ∧ IsMonotone g ∧
        expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ g x)) ∧
        (0 < ρ → ρ < 1 →
          expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp ρ g x)) →
          ∃ m : Fin N → Bool, ∀ x, g x = f (fun y => Bool.xor (x y) (m y)))) := by
  intro N f ρ hbal hbool hρ0 hρ1
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ g : (Fin N → Bool) → ℝ,
        IsBalanced g ∧ IsBoolean g ∧
        (∀ i : Fin N, i.val < k →
          ∀ x y : Fin N → Bool, (∀ t, x t ≤ y t) → (∀ t, t ≠ i → x t = y t) → g x ≤ g y) ∧
        expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ g x)) ∧
        (0 < ρ → ρ < 1 →
          expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp ρ g x)) →
          ∃ m : Fin N → Bool, ∀ x, g x = f (fun y => Bool.xor (x y) (m y))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨f, hbal, hbool, fun i hi => by omega, le_refl _,
        fun _ _ _ => ⟨fun _ => false, fun x => by simp⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, hg_bal, hg_bool, hg_mono, hg_le, hg_eq⟩ := ih (Nat.le_of_succ_le hk)
      let j : Fin N := ⟨k, hk⟩
      obtain ⟨hstep_le, hstep_eq⟩ := shift_step j g ρ hρ0 hρ1
      refine ⟨shift j g, shift_balanced j hg_bal, shift_boolean j hg_bool, ?_,
        le_trans hg_le hstep_le, ?_⟩
      · intro i hi
        by_cases hij : i = j
        · subst hij; exact shift_mono_j j g
        · have hik : i.val < k := by
            have : i.val ≠ j.val := fun h => hij (Fin.ext h)
            dsimp [j] at this; omega
          exact shift_preserves_mono j i hij (hg_mono i hik)
      · intro hρ0' hρ1' hfull_eq
        have hg_mid_eq : expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp ρ g x)) :=
          le_antisymm hg_le (hfull_eq ▸ hstep_le)
        have hstep_mid_eq : expect (fun x => F9 (noiseOp ρ g x)) =
            expect (fun x => F9 (noiseOp ρ (shift j g) x)) :=
          le_antisymm hstep_le (hfull_eq.symm.le.trans hg_le)
        obtain ⟨m, hm⟩ := hg_eq hρ0' hρ1' hg_mid_eq
        rcases hstep_eq hρ0' hρ1' hstep_mid_eq with hsame | hflip
        · refine ⟨m, fun x => ?_⟩
          rw [hsame, hm]
        · refine ⟨fun y => if y = j then !(m y) else m y, fun x => ?_⟩
          rw [hflip]; dsimp only; rw [hm]
          congr 1
          ext y
          by_cases hy : y = j
          · subst hy; simp
          · simp [hy]
  obtain ⟨g, hg_bal, hg_bool, hg_mono, hg_le, hg_eq⟩ := hind N le_rfl
  have hmono : IsMonotone g := by
    intro x y hxy
    have hchain : ∀ k : ℕ, k ≤ N →
        let z : Fin N → Bool := fun i => if i.val < k then y i else x i
        g x ≤ g z := by
      intro k
      induction k with
      | zero =>
        intro _; simp
      | succ k ih =>
        intro hk
        have hk' := ih (Nat.le_of_succ_le hk)
        let j : Fin N := ⟨k, hk⟩
        let z₁ : Fin N → Bool := fun i => if i.val < k then y i else x i
        let z₂ : Fin N → Bool := fun i => if i.val < k + 1 then y i else x i
        have hz_le : ∀ t, z₁ t ≤ z₂ t := by
          intro t
          dsimp [z₁, z₂]
          by_cases ht1 : t.val < k
          · have ht2 : t.val < k + 1 := by omega
            simp [ht1, ht2]
          · by_cases ht2 : t.val < k + 1
            · simp [ht1, ht2, hxy t]
            · simp [ht1, ht2]
        have hz_eq : ∀ t, t ≠ j → z₁ t = z₂ t := by
          intro t htj
          have hval : t.val ≠ k := fun h => htj (Fin.ext h)
          dsimp [z₁, z₂]
          by_cases ht1 : t.val < k
          · have ht2 : t.val < k + 1 := by omega
            simp [ht1, ht2]
          · have ht2 : ¬ t.val < k + 1 := by omega
            simp [ht1, ht2]
        exact le_trans hk' (hg_mono j hk z₁ z₂ hz_le hz_eq)
    have hN := hchain N le_rfl
    have hz_eq_y : (fun i : Fin N => if i.val < N then y i else x i) = y := by
      ext i; simp [i.isLt]
    simpa [hz_eq_y] using hN
  exact ⟨g, hg_bal, hg_bool, hmono, hg_le, hg_eq⟩
