-- Prove2me | solution 1 for SymQStab.Nine.exteriorHighMidCoeffMidBand
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T10:50:16.0933+00:00
-- url     : https://prove2.me/submissions/41258598-254d-4c02-8c94-cec51bbbb8db
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_ad.hex_9f.Def_GeneralCK_statement
import Theorems.hex_bd.hex_e4.Thm_GeneralCK_mostInformativeBooleanFunction
import Theorems.hex_45.hex_9a.Thm_SymQStab_Nine_exteriorHighMidCoeffLowBand

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseKernel noiseOp F9)
open SymQStab.Structure (IsMonotone chi fc W1)


private lemma chi_mul {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∀ U : Finset (Fin N), (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then 1 else -1) else 1 := by
    intro U
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [hs, ht, Finset.mem_symmDiff] <;> cases x i <;> norm_num

private lemma expect_chi {N : ℕ} (U : Finset (Fin N)) :
    expect (chi U) = if U = ∅ then 1 else 0 := by
  unfold expect chi
  have h1 : ∀ x : Fin N → Bool, (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then (1 : ℝ) else -1) else 1 := by
    intro x
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if i ∈ U then (if b then (1 : ℝ) else -1) else 1)).symm
  rw [hps]
  by_cases hU : U = ∅
  · subst hU
    simp only [Finset.notMem_empty, ↓reduceIte, Fintype.sum_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    norm_num
  · rw [if_neg hU]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have hzero : (∏ j : Fin N, ∑ b : Bool, if j ∈ U then (if b then (1 : ℝ) else -1) else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, Fintype.sum_bool]
    rw [hzero, zero_div]

private lemma expect_chi_mul {N : ℕ} (S T : Finset (Fin N)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have hsd : ∀ A B : Finset (Fin N), (symmDiff A B = ∅ ↔ A = B) := by
    intro A B
    simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_or,
      not_and, Classical.not_not]
    exact forall_congr' fun _ => by tauto
  simp_rw [chi_mul, expect_chi, hsd]

private lemma sum_chi_mul_chi {N : ℕ} (x y : Fin N → Bool) :
    ∑ S : Finset (Fin N), chi S x * chi S y = if x = y then (2 : ℝ) ^ N else 0 := by
  have h1 : ∀ S : Finset (Fin N), chi S x * chi S y =
      ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  simp_rw [h1]
  have hpow : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := by ext S; simp
  rw [← hpow, ← Finset.prod_one_add]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · rw [if_neg hxy]
    have hne : ∃ i, x i ≠ y i := by by_contra h; push_neg at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma walsh_expansion {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    f x = ∑ S : Finset (Fin N), fc f S * chi S x := by
  unfold fc expect
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin N → Bool,
      (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * (if x = y then (2 : ℝ) ^ N else 0) := by
    intro y
    have hmul : (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * ∑ S : Finset (Fin N), chi S x * chi S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hmul, sum_chi_mul_chi]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

private lemma noiseOp_chi {N : ℕ} (ρ : ℝ) (S : Finset (Fin N)) (x : Fin N → Bool) :
    noiseOp ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold noiseOp noiseKernel chi
  have h1 : ∀ y : Fin N → Bool,
      (∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
      ∏ i : Fin N, (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if y i then (1 : ℝ) else -1) else 1) := by
    intro y
    have hS : (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
        ∏ i : Fin N, if i ∈ S then (if y i then (1 : ℝ) else -1) else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
    rw [hS, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
    (if i ∈ S then (if b then (1 : ℝ) else -1) else 1))).symm
  rw [hps]
  have hcoord : ∀ i : Fin N,
      (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if b then (1 : ℝ) else -1) else 1)) =
      if i ∈ S then ρ * (if x i then (1 : ℝ) else -1) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [hi, hx] <;> ring
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  have hfil : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
  rw [hfil, Finset.prod_mul_distrib, Finset.prod_const]

private lemma noiseOp_walsh {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = ∑ S : Finset (Fin N), ρ ^ S.card * fc f S * chi S x := by
  have hf : f = fun y => ∑ S : Finset (Fin N), fc f S * chi S y := funext (walsh_expansion f)
  conv_lhs => rw [hf]
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : (∑ y, noiseKernel ρ x y * (fc f S * chi S y)) = fc f S * noiseOp ρ (chi S) x := by
    unfold noiseOp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hS, noiseOp_chi]
  ring


private lemma noiseKernel_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Fin N → Bool) :
    0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : -1 ≤ ρ := (abs_le.mp hρ).1
  have h2 : ρ ≤ 1 := (abs_le.mp hρ).2
  split_ifs <;> linarith

private lemma sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y : Fin N → Bool, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  have h := Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

private lemma expect_noiseOp_mul {N : ℕ} (a b : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => noiseOp a f x * noiseOp b f x) =
      ∑ S : Finset (Fin N), a ^ S.card * b ^ S.card * fc f S ^ 2 := by
  have hpow : ∀ x, noiseOp a f x * noiseOp b f x =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, noiseOp_walsh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  rw [noiseOp_walsh]
  simp only [one_pow, one_mul]
  exact (walsh_expansion f x).symm

private lemma expect_mono {N : ℕ} {f h : (Fin N → Bool) → ℝ} (hfh : ∀ x, f x ≤ h x) :
    expect f ≤ expect h := by
  unfold expect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hfh x) (by positivity)


private lemma abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} {g : (Fin N → Bool) → ℝ}
    (hρ : |ρ| ≤ 1) (hg : IsBoolean g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  have hbdd : ∀ y, |g y| ≤ 1 := fun y => by rcases hg y with h | h <;> simp [h]
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hbdd y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma expect_affine {N : ℕ} (c₀ c₁ c₂ : ℝ) (f h : (Fin N → Bool) → ℝ) :
    expect (fun x => c₀ + c₁ * f x + c₂ * h x) = c₀ + c₁ * expect f + c₂ * expect h := by
  unfold expect
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  push_cast
  field_simp

/-- The Parseval quadratic lower bound
`E[(1 - |T_ρ g|)(1 + |T_ρ g| - ρ²)] ≥ (1 - ρ)(1 + ρ - W₁(g) ρ²)`. -/
private lemma quad_lower {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) ≤
      expect (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) := by
  set f : (Fin N → Bool) → ℝ := noiseOp ρ g with hf
  have hpt : ∀ x, (1 - ρ ^ 2) + (-1) * (f x * f x) + ρ ^ 2 * (f x * g x) ≤
      (1 - |f x|) * (1 + |f x| - ρ ^ 2) := by
    intro x
    have hfg : f x * g x ≤ |f x| := by
      rcases hbool x with h | h <;> rw [h]
      · simpa using le_abs_self (f x)
      · simpa using neg_le_abs (f x)
    have hsq : f x * f x = |f x| ^ 2 := by rw [sq_abs]; ring
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left hfg hρ2]
  have hE := expect_mono hpt
  rw [expect_affine] at hE
  have hff : expect (fun x => f x * f x) =
      ∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * fc g S ^ 2 := expect_noiseOp_mul ρ ρ g
  have hfg : expect (fun x => f x * g x) =
      ∑ S : Finset (Fin N), ρ ^ S.card * 1 ^ S.card * fc g S ^ 2 := by
    rw [← expect_noiseOp_mul ρ 1 g]
    simp_rw [noiseOp_one]
    rfl
  rw [hff, hfg] at hE
  have hfc0 : fc g ∅ = 0 := by
    unfold fc expect chi IsBalanced at *
    simp [hbal]
  have hW1_eq : W1 g = ∑ S : Finset (Fin N), if S.card = 1 then fc g S ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    unfold W1
    refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i _ j _ h; simpa using h
    · intro S hS
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
      exact ⟨i, Finset.mem_univ i, hi.symm⟩
    · intro i _; rfl
  have hcomb : (ρ ^ 3 - ρ ^ 2) * W1 g ≤
      -(∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * fc g S ^ 2) +
        ρ ^ 2 * ∑ S : Finset (Fin N), ρ ^ S.card * 1 ^ S.card * fc g S ^ 2 := by
    rw [hW1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    simp only [one_pow, mul_one]
    by_cases h1 : S.card = 1
    · rw [if_pos h1, h1]; ring_nf; exact le_refl _
    · rw [if_neg h1, mul_zero]
      by_cases hS0 : S = ∅
      · subst hS0; simp [hfc0]
      · have hcard : 2 ≤ S.card := by
          have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          omega
        have hpow : ρ ^ S.card ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 hcard
        have hk : 0 ≤ ρ ^ S.card := pow_nonneg hρ0 _
        have := mul_le_mul_of_nonneg_left hpow hk
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (fc g S))]
  have hid : (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) = (1 - ρ ^ 2) + (ρ ^ 3 - ρ ^ 2) * W1 g := by ring
  rw [hid]
  linarith

/-- `255 - F₉(t) = (1 - |t|) Q(|t|)` with `Q` the positive-coefficient septic below. -/
private lemma F9_factor (t : ℝ) :
    255 - F9 t = (1 - |t|) * (9 * |t| ^ 7 + 9 * |t| ^ 6 + 93 * |t| ^ 5 + 93 * |t| ^ 4 +
      219 * |t| ^ 3 + 219 * |t| ^ 2 + 255 * |t| + 255) := by
  have ht : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hF : F9 t = 36 * t ^ 2 + 126 * (t ^ 2) ^ 2 + 84 * (t ^ 2) ^ 3 + 9 * (t ^ 2) ^ 4 := by
    unfold F9; ring
  rw [hF, ht]
  ring


/-! ## Balanced Courtade–Kumar from the platform's general Courtade–Kumar theorem -/

private lemma ck_kernel_sum {N : ℕ} (p : ℝ) (y : Fin N → Bool) :
    ∑ x, GeneralCK.noiseKernel p x y = 1 := by
  unfold GeneralCK.noiseKernel
  rw [← Fintype.prod_sum (fun i b => if b = y i then 1 - p else p)]
  refine Finset.prod_eq_one fun i _ => ?_
  cases h : y i <;> simp

private lemma ck_kernel_eq {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    GeneralCK.noiseKernel ((1 - ρ) / 2) x y = noiseKernel ρ y x := by
  unfold GeneralCK.noiseKernel noiseKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x i = y i
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- The balanced Courtade–Kumar inequality in expectation form, from the platform's
general Courtade–Kumar theorem. -/
private lemma ck_expect {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbal : IsBalanced g)
    (hbool : IsBoolean g) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    Real.binEntropy ((1 - ρ) / 2) ≤
      expect (fun y => Real.binEntropy ((1 + noiseOp ρ g y) / 2)) := by
  set p : ℝ := (1 - ρ) / 2 with hp
  set f : (Fin N → Bool) → Bool := fun x => decide (g x = 1) with hf
  have hCK := GeneralCK.mostInformativeBooleanFunction N f p (by rw [hp]; linarith)
    (by rw [hp]; linarith)
  set c : ℝ := (2 : ℝ) ^ (-(N : ℤ)) with hc
  have hcpos : 0 < c := by positivity
  have hc2 : c * 2 ^ N = 1 := by
    rw [hc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  -- π(y) = P(f = true | y)
  set π : (Fin N → Bool) → ℝ := fun y => ∑ x, if f x = true then
      GeneralCK.noiseKernel p x y else 0 with hπ
  have hπc : ∀ y, ∑ x, (if f x = false then GeneralCK.noiseKernel p x y else 0) = 1 - π y := by
    intro y
    rw [← ck_kernel_sum p y, hπ, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases f x <;> simp
  have hπT : ∀ y, (1 + noiseOp ρ g y) / 2 = π y := by
    intro y
    have hg : ∀ x, g x = 2 * (if f x = true then 1 else 0) - 1 := by
      intro x
      rcases hbool x with h | h <;> simp only [hf, h, decide_true, decide_eq_true_eq] <;> norm_num
    have : noiseOp ρ g y = 2 * π y - 1 := by
      unfold noiseOp
      rw [hπ, ← ck_kernel_sum p y, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← ck_kernel_eq ρ x y, hg x]
      split_ifs <;> ring
    rw [this]; ring
  -- marginal of f(X)
  have hcount : ∑ x, (if f x = true then (1 : ℝ) else 0) = 2 ^ N / 2 := by
    have hsplit : ∀ x, g x = 2 * (if f x = true then (1 : ℝ) else 0) - 1 := by
      intro x
      rcases hbool x with h | h <;> simp only [hf, h, decide_true, decide_eq_true_eq] <;> norm_num
    have hsum : ∑ x, g x = 2 * ∑ x, (if f x = true then (1 : ℝ) else 0) - 2 ^ N := by
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    have := hbal
    unfold IsBalanced at this
    linarith
  have hmargT : ∑ y, GeneralCK.jointMass f p true y = 1 / 2 := by
    unfold GeneralCK.jointMass
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ x, ∑ y, (if f x = true then GeneralCK.noiseKernel p x y else 0) =
        if f x = true then 1 else 0 := by
      intro x
      split_ifs
      · rw [show (fun y => GeneralCK.noiseKernel p x y) = fun y =>
            GeneralCK.noiseKernel p y x from ?_]
        · exact ck_kernel_sum p x
        · funext y
          unfold GeneralCK.noiseKernel
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases h : x i = y i
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (Ne.symm h)]
      · simp
    simp_rw [this]
    rw [hcount, ← hc2, ← hc]
    field_simp
  have hmargF : ∑ y, GeneralCK.jointMass f p false y = 1 / 2 := by
    have htot : ∑ y, GeneralCK.jointMass f p true y + ∑ y, GeneralCK.jointMass f p false y
        = 1 := by
      rw [← Finset.sum_add_distrib]
      unfold GeneralCK.jointMass
      simp_rw [← mul_add, ← Finset.sum_add_distrib]
      have : ∀ y x, ((if f x = true then GeneralCK.noiseKernel p x y else 0) +
          if f x = false then GeneralCK.noiseKernel p x y else 0) =
          GeneralCK.noiseKernel p x y := by
        intro y x; cases f x <;> simp
      simp_rw [this, ck_kernel_sum, mul_one]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm, hc2]
    linarith
  have hYmarg : ∀ y, ∑ b, GeneralCK.jointMass f p b y = c := by
    intro y
    rw [Fintype.sum_bool]
    unfold GeneralCK.jointMass
    rw [← mul_add, ← Finset.sum_add_distrib]
    have : ∀ x, ((if f x = true then GeneralCK.noiseKernel p x y else 0) +
        if f x = false then GeneralCK.noiseKernel p x y else 0) =
        GeneralCK.noiseKernel p x y := by
      intro x; cases f x <;> simp
    simp_rw [this, ck_kernel_sum, mul_one]
    exact hc.symm
  have hjointT : ∀ y, GeneralCK.jointMass f p true y = c * π y := fun y => rfl
  have hjointF : ∀ y, GeneralCK.jointMass f p false y = c * (1 - π y) := by
    intro y; unfold GeneralCK.jointMass; rw [hπc y]
  have hjoint : (∑ bp : Bool × (Fin N → Bool), Real.negMulLog
      (GeneralCK.jointMass f p bp.1 bp.2)) =
      ∑ y, (c * Real.binEntropy (π y) + Real.negMulLog c) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hjointT, hjointF, Real.negMulLog_mul, Real.negMulLog_mul,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold GeneralCK.mutualInformation GeneralCK.entropy GeneralCK.H at hCK
  rw [hjoint, Fintype.sum_bool] at hCK
  beta_reduce at hCK
  rw [hmargT, hmargF] at hCK
  simp_rw [hYmarg] at hCK
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hCK
  have hhalf : Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2) = Real.log 2 := by
    simp [Real.negMulLog, Real.log_inv]; ring
  rw [hhalf, div_self hlog2.ne'] at hCK
  have key : Real.binEntropy p ≤ c * ∑ y, Real.binEntropy (π y) := by
    have e : 1 + (∑ x : Fin N → Bool, Real.negMulLog c) / Real.log 2 -
        (c * ∑ i, Real.binEntropy (π i) + ∑ x : Fin N → Bool, Real.negMulLog c) / Real.log 2 =
        1 - (c * ∑ i, Real.binEntropy (π i)) / Real.log 2 := by ring
    rw [e, sub_le_sub_iff_left, div_le_div_iff_of_pos_right hlog2] at hCK
    exact hCK
  unfold expect
  simp_rw [hπT]
  rw [div_eq_mul_inv, mul_comm, ← zpow_natCast, ← zpow_neg]
  linarith [key]



/-! ## Entropy and logarithm bounds -/

private def Qp (u : ℝ) : ℝ :=
  9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255

private lemma Qp_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : Qp x ≤ Qp y := by
  unfold Qp
  have hk : ∀ k : ℕ, x ^ k ≤ y ^ k := fun k => pow_le_pow_left₀ h0 h k
  have := hk 2; have := hk 3; have := hk 4; have := hk 5; have := hk 6; have := hk 7
  linarith

/-- `-log(1-x)` against its Taylor partial sum (upper bound). -/
private lemma neglog_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    -Real.log (1 - x) ≤
      (∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) n
  rw [abs_of_nonneg h0] at h
  have := (abs_le.mp h).1
  linarith

/-- `-log(1-x)` against its Taylor partial sum (lower bound). -/
private lemma neglog_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) - x ^ (n + 1) / (1 - x) ≤
      -Real.log (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg h0]; exact h1) n
  rw [abs_of_nonneg h0] at h
  have := (abs_le.mp h).2
  linarith

private lemma neglog_dyadic (k : ℕ) (x : ℝ) (hx : x < 1) :
    -Real.log ((1 / 2) ^ k * (1 - x)) = k * Real.log 2 + -Real.log (1 - x) := by
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, one_div, Real.log_inv]
  ring

private lemma log_dyadic (m : ℕ) (x : ℝ) (hx : x < 1) :
    Real.log (2 ^ m / (1 - x)) = m * Real.log 2 + -Real.log (1 - x) := by
  rw [Real.log_div (by positivity) (by linarith), Real.log_pow]
  ring

/-- Tangent line of `-p log p` at `p₀`. -/
private lemma negMulLog_le_tan (p p0 : ℝ) (hp0 : 0 < p0) (hp : 0 ≤ p) :
    Real.negMulLog p ≤ p * (-Real.log p0) + (p0 - p) := by
  rcases hp.eq_or_lt with rfl | hpp
  · simp; linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hp0 hpp)
  rw [Real.log_div hp0.ne' hpp.ne'] at h
  have h3 := mul_le_mul_of_nonneg_left h hpp.le
  have h4 : p * (p0 / p - 1) = p0 - p := by field_simp
  simp only [Real.negMulLog]
  nlinarith

/-- Concavity of the binary entropy: tangent line at `q₀`, with upper bounds for the logarithms. -/
private lemma binEnt_le_tan (q q0 A B : ℝ) (hq0 : 0 < q0) (hq01 : q0 < 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hA : -Real.log q0 ≤ A) (hB : -Real.log (1 - q0) ≤ B) :
    Real.binEntropy q ≤ q * A + (1 - q) * B := by
  have k1 := negMulLog_le_tan q q0 hq0 hq
  have k2 := negMulLog_le_tan (1 - q) (1 - q0) (by linarith) (by linarith)
  have m1 : q * (-Real.log q0) ≤ q * A := mul_le_mul_of_nonneg_left hA hq
  have m2 : (1 - q) * (-Real.log (1 - q0)) ≤ (1 - q) * B :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

/-- `h(p) ≥ -p log p + p(1-p)`. -/
private lemma binEnt_ge2 (p : ℝ) (h0 : 0 ≤ p) (h1 : p < 1) :
    -(p * Real.log p) + p * (1 - p) ≤ Real.binEntropy p := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hl : Real.log (1 - p) ≤ (1 - p) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 - p by linarith)
  simp only [Real.negMulLog]
  nlinarith

private lemma piece_close {X Y Z W : ℝ} (hpos : 0 ≤ X - (Y + Z)) (hm : W ≤ Z) : Y + W ≤ X := by
  linarith

/-! ## One band `1 - ε_a < ρ ≤ 1 - ε_b` from Courtade–Kumar and Parseval -/

private theorem band_case {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (α μ K a Lb Qb εb εa : ℝ) (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hK : 0 ≤ K)
    (hεb : 0 < εb) (hεa : εa ≤ 1 / 2) (ha : 2 * εa - εa ^ 2 ≤ a)
    (hLb : Lb ≤ Real.log (2 / εa)) (hQb : Qp (1 - εb) ≤ Qb)
    (hfin : K < εb * (α * (23 / 20 + εb * (7 / 10 - 17 / 20 * εa)) +
      μ * ((Lb + 1 - εa / 2) / 2) - Qb))
    (hpt : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      α * ((1 - u) * (u + a)) + μ * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + K)
    (hlo : 1 - εa < ρ) (hhi : ρ ≤ 1 - εb) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  set ε := 1 - ρ with hεdef
  have hε0 : εb ≤ ε := by linarith
  have hε1 : ε < εa := by linarith
  have hεpos : 0 < ε := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ0]; exact hρ1
  set P : (Fin N → Bool) → ℝ := fun x =>
    (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2) with hPdef
  set H : (Fin N → Bool) → ℝ := fun x => Real.binEntropy ((1 + noiseOp ρ g x) / 2) with hHdef
  have hρa : 1 - ρ ^ 2 ≤ a := by
    have e : 1 - ρ ^ 2 = 2 * ε - ε ^ 2 := by rw [hεdef]; ring
    rw [e]
    nlinarith [mul_nonneg (show 0 ≤ εa - ε by linarith) (show 0 ≤ 2 - εa - ε by linarith)]
  have hpt' : ∀ x, 0 + α * P x + μ * H x ≤
      (255 + K) + (-1) * F9 (noiseOp ρ g x) + 0 * F9 (noiseOp ρ g x) := by
    intro x
    have ht : |noiseOp ρ g x| ≤ 1 := abs_noiseOp_le_one hρabs hbool x
    have hF := F9_factor (noiseOp ρ g x)
    simp only [hPdef, hHdef]
    set t := noiseOp ρ g x
    set u := |t| with hu
    have hu0 : 0 ≤ u := abs_nonneg t
    have hent : Real.binEntropy ((1 + t) / 2) = Real.binEntropy ((1 - u) / 2) := by
      rcases le_or_gt 0 t with h | h
      · rw [hu, abs_of_nonneg h, ← Real.binEntropy_one_sub]; ring_nf
      · rw [hu, abs_of_neg h]; ring_nf
    rw [hent]
    have hρ2 : 1 + u - ρ ^ 2 ≤ u + a := by linarith
    have hP : α * ((1 - u) * (1 + u - ρ ^ 2)) ≤ α * ((1 - u) * (u + a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ2 (by linarith)) hα
    have h := hpt u hu0 ht
    unfold Qp at h
    linarith
  have hE := expect_mono hpt'
  rw [expect_affine, expect_affine] at hE
  have hq := quad_lower hbal hbool hρ0 hρ1
  have hck := ck_expect hbal hbool hρ0 hρ1
  have hEP : ε * (23 / 20 + εb * (7 / 10 - 17 / 20 * εa)) ≤ expect P := by
    have h1 : (1 - ρ) * (1 + ρ - 17 / 20 * ρ ^ 2) ≤ (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith [sq_nonneg ρ]
    have e : (1 - ρ) * (1 + ρ - 17 / 20 * ρ ^ 2) = ε * (23 / 20 + ε * (7 / 10 - 17 / 20 * ε)) := by
      rw [hεdef]; ring
    have h2 : εb * (7 / 10 - 17 / 20 * εa) ≤ ε * (7 / 10 - 17 / 20 * ε) :=
      mul_le_mul hε0 (by linarith) (by linarith) hεpos.le
    have h3 : ε * (23 / 20 + εb * (7 / 10 - 17 / 20 * εa)) ≤
        ε * (23 / 20 + ε * (7 / 10 - 17 / 20 * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hεpos.le
    linarith
  have hEH : ε / 2 * (Lb + 1 - εa / 2) ≤ expect H := by
    have hb := binEnt_ge2 (ε / 2) (by linarith) (by linarith)
    have hlog : Lb ≤ -Real.log (ε / 2) := by
      have h1 : Real.log (2 / εa) ≤ Real.log (2 / ε) :=
        Real.log_le_log (div_pos (by norm_num) (by linarith)) (div_le_div_of_nonneg_left (by norm_num) hεpos hε1.le)
      have e2 : Real.log (2 / ε) = -Real.log (ε / 2) := by rw [← Real.log_inv, inv_div]
      linarith
    have h3 : ε / 2 * Lb ≤ ε / 2 * (-Real.log (ε / 2)) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    have h4 : ε / 2 * (1 - εa / 2) ≤ ε / 2 * (1 - ε / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e3 : (1 - ρ) / 2 = ε / 2 := rfl
    rw [e3] at hck
    nlinarith
  have hF9ρ : F9 ρ = 255 - ε * Qp ρ := by rw [hεdef]; unfold F9 Qp; ring
  have hQρ : Qp ρ ≤ Qb := le_trans (Qp_mono hρ0 hhi) hQb
  set C := α * (23 / 20 + εb * (7 / 10 - 17 / 20 * εa)) + μ * ((Lb + 1 - εa / 2) / 2) - Qb
    with hC
  have hCpos : 0 < C := by
    by_contra hneg
    push Not at hneg
    have : εb * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hεb.le hneg
    linarith
  have hKC : K < ε * C := lt_of_lt_of_le hfin (mul_le_mul_of_nonneg_right hε0 hCpos.le)
  have m1 := mul_le_mul_of_nonneg_left hEP hα
  have m2 := mul_le_mul_of_nonneg_left hEH hμ
  have m3 := mul_le_mul_of_nonneg_left hQρ hεpos.le
  rw [hF9ρ]
  have e4 : ε * C = α * (ε * (23 / 20 + εb * (7 / 10 - 17 / 20 * εa))) +
      μ * (ε / 2 * (Lb + 1 - εa / 2)) - ε * Qb := by rw [hC]; ring
  linarith


/-! ## Tangent lines of the binary entropy -/

private lemma tan_7_16 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (8266790419 / 10000000000 : ℝ) + (1 - q) * (1438411813 / 2500000000 : ℝ) := by
  refine binEnt_le_tan q (7 / 16 : ℝ) (8266790419 / 10000000000 : ℝ) (1438411813 / 2500000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (7 / 16 : ℝ) = (1 / 2) ^ 1 * (1 - (1 / 8 : ℝ)) by norm_num, neglog_dyadic 1 (1 / 8 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 8 : ℝ) (by norm_num) (by norm_num) 6
    have hv : (∑ i ∈ Finset.range 6, (1 / 8 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 8 : ℝ) ^ (6 + 1) / (1 - (1 / 8 : ℝ)) ≤ (1335318611 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (7 / 16 : ℝ) (by norm_num) (by norm_num) 17
    have hv : (∑ i ∈ Finset.range 17, (7 / 16 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (7 / 16 : ℝ) ^ (17 + 1) / (1 - (7 / 16 : ℝ)) ≤ (1438411813 / 2500000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_8 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (9808295431 / 10000000000 : ℝ) + (1 - q) * (2350021199 / 5000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 8 : ℝ) (9808295431 / 10000000000 : ℝ) (2350021199 / 5000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 8 : ℝ) = (1 / 2) ^ 1 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 1 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 8 : ℝ) (by norm_num) (by norm_num) 14
    have hv : (∑ i ∈ Finset.range 14, (3 / 8 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 8 : ℝ) ^ (14 + 1) / (1 - (3 / 8 : ℝ)) ≤ (2350021199 / 5000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_11_32 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (10678409951 / 10000000000 : ℝ) + (1 - q) * (2106069607 / 5000000000 : ℝ) := by
  refine binEnt_le_tan q (11 / 32 : ℝ) (10678409951 / 10000000000 : ℝ) (2106069607 / 5000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (11 / 32 : ℝ) = (1 / 2) ^ 1 * (1 - (5 / 16 : ℝ)) by norm_num, neglog_dyadic 1 (5 / 16 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (5 / 16 : ℝ) (by norm_num) (by norm_num) 12
    have hv : (∑ i ∈ Finset.range 12, (5 / 16 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (5 / 16 : ℝ) ^ (12 + 1) / (1 - (5 / 16 : ℝ)) ≤ (3746938143 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (11 / 32 : ℝ) (by norm_num) (by norm_num) 13
    have hv : (∑ i ∈ Finset.range 13, (11 / 32 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (11 / 32 : ℝ) ^ (13 + 1) / (1 - (11 / 32 : ℝ)) ≤ (2106069607 / 5000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_19_64 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (12144449757 / 10000000000 : ℝ) + (1 - q) * (110069127 / 312500000 : ℝ) := by
  refine binEnt_le_tan q (19 / 64 : ℝ) (12144449757 / 10000000000 : ℝ) (110069127 / 312500000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (19 / 64 : ℝ) = (1 / 2) ^ 1 * (1 - (13 / 32 : ℝ)) by norm_num, neglog_dyadic 1 (13 / 32 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (13 / 32 : ℝ) (by norm_num) (by norm_num) 15
    have hv : (∑ i ∈ Finset.range 15, (13 / 32 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (13 / 32 : ℝ) ^ (15 + 1) / (1 - (13 / 32 : ℝ)) ≤ (5212977949 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (19 / 64 : ℝ) (by norm_num) (by norm_num) 11
    have hv : (∑ i ∈ Finset.range 11, (19 / 64 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (19 / 64 : ℝ) ^ (11 + 1) / (1 - (19 / 64 : ℝ)) ≤ (110069127 / 312500000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_17_64 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (828543881 / 625000000 : ℝ) + (1 - q) * (3087360583 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (17 / 64 : ℝ) (828543881 / 625000000 : ℝ) (3087360583 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (17 / 64 : ℝ) = (1 / 2) ^ 1 * (1 - (15 / 32 : ℝ)) by norm_num, neglog_dyadic 1 (15 / 32 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (15 / 32 : ℝ) (by norm_num) (by norm_num) 19
    have hv : (∑ i ∈ Finset.range 19, (15 / 32 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (15 / 32 : ℝ) ^ (19 + 1) / (1 - (15 / 32 : ℝ)) ≤ (395326893 / 625000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (17 / 64 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (17 / 64 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (17 / 64 : ℝ) ^ (10 + 1) / (1 - (17 / 64 : ℝ)) ≤ (3087360583 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_1_4 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (108304247 / 78125000 : ℝ) + (1 - q) * (2876823623 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (1 / 4 : ℝ) (108304247 / 78125000 : ℝ) (2876823623 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_15_64 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (14508329359 / 10000000000 : ℝ) + (1 - q) * (2136507 / 8000000 : ℝ) := by
  refine binEnt_le_tan q (15 / 64 : ℝ) (14508329359 / 10000000000 : ℝ) (2136507 / 8000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (15 / 64 : ℝ) = (1 / 2) ^ 2 * (1 - (1 / 16 : ℝ)) by norm_num, neglog_dyadic 2 (1 / 16 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 16 : ℝ) (by norm_num) (by norm_num) 5
    have hv : (∑ i ∈ Finset.range 5, (1 / 16 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 16 : ℝ) ^ (5 + 1) / (1 - (1 / 16 : ℝ)) ≤ (645385743 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (15 / 64 : ℝ) (by norm_num) (by norm_num) 9
    have hv : (∑ i ∈ Finset.range 9, (15 / 64 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (15 / 64 : ℝ) ^ (9 + 1) / (1 - (15 / 64 : ℝ)) ≤ (2136507 / 8000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_7_32 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (15198262227 / 10000000000 : ℝ) + (1 - q) * (1234301839 / 5000000000 : ℝ) := by
  refine binEnt_le_tan q (7 / 32 : ℝ) (15198262227 / 10000000000 : ℝ) (1234301839 / 5000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (7 / 32 : ℝ) = (1 / 2) ^ 2 * (1 - (1 / 8 : ℝ)) by norm_num, neglog_dyadic 2 (1 / 8 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 8 : ℝ) (by norm_num) (by norm_num) 6
    have hv : (∑ i ∈ Finset.range 6, (1 / 8 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 8 : ℝ) ^ (6 + 1) / (1 - (1 / 8 : ℝ)) ≤ (1335318611 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (7 / 32 : ℝ) (by norm_num) (by norm_num) 9
    have hv : (∑ i ∈ Finset.range 9, (7 / 32 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (7 / 32 : ℝ) ^ (9 + 1) / (1 - (7 / 32 : ℝ)) ≤ (1234301839 / 5000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_13_64 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (15939340407 / 10000000000 : ℝ) + (1 - q) * (2270581093 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (13 / 64 : ℝ) (15939340407 / 10000000000 : ℝ) (2270581093 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (13 / 64 : ℝ) = (1 / 2) ^ 2 * (1 - (3 / 16 : ℝ)) by norm_num, neglog_dyadic 2 (3 / 16 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (3 / 16 : ℝ) (by norm_num) (by norm_num) 8
    have hv : (∑ i ∈ Finset.range 8, (3 / 16 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 16 : ℝ) ^ (8 + 1) / (1 - (3 / 16 : ℝ)) ≤ (2076396791 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (13 / 64 : ℝ) (by norm_num) (by norm_num) 8
    have hv : (∑ i ∈ Finset.range 8, (13 / 64 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (13 / 64 : ℝ) ^ (8 + 1) / (1 - (13 / 64 : ℝ)) ≤ (2270581093 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_1_8 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (324912741 / 156250000 : ℝ) + (1 - q) * (1335318611 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (1 / 8 : ℝ) (324912741 / 156250000 : ℝ) (1335318611 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (1 / 8 : ℝ) (by norm_num) (by norm_num) 6
    have hv : (∑ i ∈ Finset.range 6, (1 / 8 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 8 : ℝ) ^ (6 + 1) / (1 - (1 / 8 : ℝ)) ≤ (1335318611 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_32 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (23671239047 / 10000000000 : ℝ) + (1 - q) * (98440699 / 1000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 32 : ℝ) (23671239047 / 10000000000 : ℝ) (98440699 / 1000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 32 : ℝ) = (1 / 2) ^ 3 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 3 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 32 : ℝ) (by norm_num) (by norm_num) 5
    have hv : (∑ i ∈ Finset.range 5, (3 / 32 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 32 : ℝ) ^ (5 + 1) / (1 - (3 / 32 : ℝ)) ≤ (98440699 / 1000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_5_64 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (12747228911 / 5000000000 : ℝ) + (1 - q) * (162691691 / 2000000000 : ℝ) := by
  refine binEnt_le_tan q (5 / 64 : ℝ) (12747228911 / 5000000000 : ℝ) (162691691 / 2000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (5 / 64 : ℝ) = (1 / 2) ^ 3 * (1 - (3 / 8 : ℝ)) by norm_num, neglog_dyadic 3 (3 / 8 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (3 / 8 : ℝ) (by norm_num) (by norm_num) 14
    have hv : (∑ i ∈ Finset.range 14, (3 / 8 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 8 : ℝ) ^ (14 + 1) / (1 - (3 / 8 : ℝ)) ≤ (2350021199 / 5000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (5 / 64 : ℝ) (by norm_num) (by norm_num) 5
    have hv : (∑ i ∈ Finset.range 5, (5 / 64 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (5 / 64 : ℝ) ^ (5 + 1) / (1 - (5 / 64 : ℝ)) ≤ (162691691 / 2000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_1_16 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (108304247 / 39062500 : ℝ) + (1 - q) * (645385743 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (1 / 16 : ℝ) (108304247 / 39062500 : ℝ) (645385743 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (1 / 16 : ℝ) = (1 / 2) ^ 4 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (1 / 16 : ℝ) (by norm_num) (by norm_num) 5
    have hv : (∑ i ∈ Finset.range 5, (1 / 16 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 16 : ℝ) ^ (5 + 1) / (1 - (1 / 16 : ℝ)) ≤ (645385743 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_64 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (6120542171 / 2000000000 : ℝ) + (1 - q) * (30005881 / 625000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 64 : ℝ) (6120542171 / 2000000000 : ℝ) (30005881 / 625000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 64 : ℝ) = (1 / 2) ^ 4 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 4 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 64 : ℝ) (by norm_num) (by norm_num) 4
    have hv : (∑ i ∈ Finset.range 4, (3 / 64 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 64 : ℝ) ^ (4 + 1) / (1 - (3 / 64 : ℝ)) ≤ (30005881 / 625000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_128 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (37534182663 / 10000000000 : ℝ) + (1 - q) * (59291897 / 2500000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 128 : ℝ) (37534182663 / 10000000000 : ℝ) (59291897 / 2500000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 128 : ℝ) = (1 / 2) ^ 5 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 5 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 128 : ℝ) (by norm_num) (by norm_num) 3
    have hv : (∑ i ∈ Finset.range 3, (3 / 128 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 128 : ℝ) ^ (3 + 1) / (1 - (3 / 128 : ℝ)) ≤ (59291897 / 2500000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_1_64 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (324912741 / 78125000 : ℝ) + (1 - q) * (6299361 / 400000000 : ℝ) := by
  refine binEnt_le_tan q (1 / 64 : ℝ) (324912741 / 78125000 : ℝ) (6299361 / 400000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (1 / 64 : ℝ) = (1 / 2) ^ 6 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (1 / 64 : ℝ) (by norm_num) (by norm_num) 3
    have hv : (∑ i ∈ Finset.range 3, (1 / 64 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 64 : ℝ) ^ (3 + 1) / (1 - (1 / 64 : ℝ)) ≤ (6299361 / 400000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_256 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (44465654471 / 10000000000 : ℝ) + (1 - q) * (117879701 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 256 : ℝ) (44465654471 / 10000000000 : ℝ) (117879701 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 256 : ℝ) = (1 / 2) ^ 6 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 6 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 256 : ℝ) (by norm_num) (by norm_num) 3
    have hv : (∑ i ∈ Finset.range 3, (3 / 256 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 256 : ℝ) ^ (3 + 1) / (1 - (3 / 256 : ℝ)) ≤ (117879701 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_512 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (51397126279 / 10000000000 : ℝ) + (1 - q) * (11753487 / 2000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 512 : ℝ) (51397126279 / 10000000000 : ℝ) (11753487 / 2000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 512 : ℝ) = (1 / 2) ^ 7 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 7 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 512 : ℝ) (by norm_num) (by norm_num) 2
    have hv : (∑ i ∈ Finset.range 2, (3 / 512 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 512 : ℝ) ^ (2 + 1) / (1 - (3 / 512 : ℝ)) ≤ (11753487 / 2000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_1024 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (58328598087 / 10000000000 : ℝ) + (1 - q) * (29340043 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 1024 : ℝ) (58328598087 / 10000000000 : ℝ) (29340043 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 1024 : ℝ) = (1 / 2) ^ 8 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 8 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 1024 : ℝ) (by norm_num) (by norm_num) 2
    have hv : (∑ i ∈ Finset.range 2, (3 / 1024 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 1024 : ℝ) ^ (2 + 1) / (1 - (3 / 1024 : ℝ)) ≤ (29340043 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_2048 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (13052013979 / 2000000000 : ℝ) + (1 - q) * (7329599 / 5000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 2048 : ℝ) (13052013979 / 2000000000 : ℝ) (7329599 / 5000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 2048 : ℝ) = (1 / 2) ^ 9 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 9 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 2048 : ℝ) (by norm_num) (by norm_num) 2
    have hv : (∑ i ∈ Finset.range 2, (3 / 2048 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 2048 : ℝ) ^ (2 + 1) / (1 - (3 / 2048 : ℝ)) ≤ (7329599 / 5000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_1_1024 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (108304247 / 15625000 : ℝ) + (1 - q) * (2443793 / 2500000000 : ℝ) := by
  refine binEnt_le_tan q (1 / 1024 : ℝ) (108304247 / 15625000 : ℝ) (2443793 / 2500000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (1 / 1024 : ℝ) = (1 / 2) ^ 10 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (1 / 1024 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (1 / 1024 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 1024 : ℝ) ^ (1 + 1) / (1 - (1 / 1024 : ℝ)) ≤ (2443793 / 2500000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_4096 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (72191541703 / 10000000000 : ℝ) + (1 - q) * (1832397 / 2500000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 4096 : ℝ) (72191541703 / 10000000000 : ℝ) (1832397 / 2500000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 4096 : ℝ) = (1 / 2) ^ 10 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 10 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 4096 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (3 / 4096 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 4096 : ℝ) ^ (1 + 1) / (1 - (3 / 4096 : ℝ)) ≤ (1832397 / 2500000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_1_2048 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (1191346717 / 156250000 : ℝ) + (1 - q) * (2442599 / 5000000000 : ℝ) := by
  refine binEnt_le_tan q (1 / 2048 : ℝ) (1191346717 / 156250000 : ℝ) (2442599 / 5000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (1 / 2048 : ℝ) = (1 / 2) ^ 11 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (1 / 2048 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (1 / 2048 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 2048 : ℝ) ^ (1 + 1) / (1 - (1 / 2048 : ℝ)) ≤ (2442599 / 5000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_8192 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (79123013511 / 10000000000 : ℝ) + (1 - q) * (3663451 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 8192 : ℝ) (79123013511 / 10000000000 : ℝ) (3663451 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 8192 : ℝ) = (1 / 2) ^ 11 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 11 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 8192 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (3 / 8192 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 8192 : ℝ) ^ (1 + 1) / (1 - (3 / 8192 : ℝ)) ≤ (3663451 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_16384 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (86054485319 / 10000000000 : ℝ) + (1 - q) * (1831391 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 16384 : ℝ) (86054485319 / 10000000000 : ℝ) (1831391 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 16384 : ℝ) = (1 / 2) ^ 12 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 12 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 16384 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (3 / 16384 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 16384 : ℝ) ^ (1 + 1) / (1 - (3 / 16384 : ℝ)) ≤ (1831391 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_1_8192 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (1407955211 / 156250000 : ℝ) + (1 - q) * (1220853 / 10000000000 : ℝ) := by
  refine binEnt_le_tan q (1 / 8192 : ℝ) (1407955211 / 156250000 : ℝ) (1220853 / 10000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (1 / 8192 : ℝ) = (1 / 2) ^ 13 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (1 / 8192 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (1 / 8192 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 8192 : ℝ) ^ (1 + 1) / (1 - (1 / 8192 : ℝ)) ≤ (1220853 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_32768 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (92985957127 / 10000000000 : ℝ) + (1 - q) * (228903 / 2500000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 32768 : ℝ) (92985957127 / 10000000000 : ℝ) (228903 / 2500000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 32768 : ℝ) = (1 / 2) ^ 13 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 13 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 32768 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (3 / 32768 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 32768 : ℝ) ^ (1 + 1) / (1 - (3 / 32768 : ℝ)) ≤ (228903 / 2500000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_65536 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (19983485787 / 2000000000 : ℝ) + (1 - q) * (91557 / 2000000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 65536 : ℝ) (19983485787 / 2000000000 : ℝ) (91557 / 2000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 65536 : ℝ) = (1 / 2) ^ 14 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 14 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 65536 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (3 / 65536 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 65536 : ℝ) ^ (1 + 1) / (1 - (3 / 65536 : ℝ)) ≤ (91557 / 2000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_3_131072 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (106848900743 / 10000000000 : ℝ) + (1 - q) * (28611 / 1250000000 : ℝ) := by
  refine binEnt_le_tan q (3 / 131072 : ℝ) (106848900743 / 10000000000 : ℝ) (28611 / 1250000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (3 / 131072 : ℝ) = (1 / 2) ^ 15 * (1 - (1 / 4 : ℝ)) by norm_num, neglog_dyadic 15 (1 / 4 : ℝ) (by norm_num)]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    have hs := neglog_le (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
    have hv : (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) ≤ (2876823623 / 10000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (3 / 131072 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (3 / 131072 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (3 / 131072 : ℝ) ^ (1 + 1) / (1 - (3 / 131072 : ℝ)) ≤ (28611 / 1250000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith

private lemma tan_1_131072 (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.binEntropy q ≤ q * (1841172199 / 156250000 : ℝ) + (1 - q) * (15259 / 2000000000 : ℝ) := by
  refine binEnt_le_tan q (1 / 131072 : ℝ) (1841172199 / 156250000 : ℝ) (15259 / 2000000000 : ℝ) (by norm_num) (by norm_num) h0 h1 ?_ ?_
  · rw [show (1 / 131072 : ℝ) = (1 / 2) ^ 17 by norm_num, Real.log_pow, one_div, Real.log_inv]
    have hl : Real.log 2 < (6931471808 / 10000000000 : ℝ) :=
      lt_of_lt_of_eq Real.log_two_lt_d9 (by norm_num)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    linarith
  · have hs := neglog_le (1 / 131072 : ℝ) (by norm_num) (by norm_num) 1
    have hv : (∑ i ∈ Finset.range 1, (1 / 131072 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 131072 : ℝ) ^ (1 + 1) / (1 - (1 / 131072 : ℝ)) ≤ (15259 / 2000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith


/-! ## Band 1: ε ∈ [1/128, 1/100) -/

private lemma pc_1_0 (u : ℝ) (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (1 / 4 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (0 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (0 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_16 ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((0 : ℝ) + (1 / 4 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) * (((0 : ℝ) + (1 / 4 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (8266790419 / 10000000000 : ℝ) + (1 - (1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (1438411813 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (2107311995485687 / 20000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (11711449702664317 / 16000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (176094441098854151 / 80000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (298902314802165509 / 80000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (62502384351655679 / 16000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (205447550011079923 / 80000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (16511857136553713 / 16000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (18411925209999191 / 80000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (107758189274639 / 5000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_1 (u : ℝ) (h0 : (1 / 4 : ℝ) ≤ u) (h1 : u ≤ (3 / 8 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 4 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (1 / 4 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_11_32 ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) * (((1 / 4 : ℝ) + (1 / 8 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (10678409951 / 10000000000 : ℝ) + (1 - (1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2106069607 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (909405284858603 / 40000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (25273915444283607 / 160000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (76039755209727963 / 160000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (129145358803145353 / 160000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (21612149197132581 / 25600000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (177528671326595289 / 320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (284747548209432661 / 1280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (63143254924958409 / 1280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (93409834636240419 / 20480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_2 (u : ℝ) (h0 : (3 / 8 : ℝ) ≤ u) (h1 : u ≤ (7 / 16 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (3 / 8 : ℝ) + (1 / 16 : ℝ) * s :=
    ⟨(u - (3 / 8 : ℝ)) * (16 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_19_64 ((1 - ((3 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((3 / 8 : ℝ) + (1 / 16 : ℝ) * s)) * Qp ((3 / 8 : ℝ) + (1 / 16 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((3 / 8 : ℝ) + (1 / 16 : ℝ) * s)) * (((3 / 8 : ℝ) + (1 / 16 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((3 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2 * (12144449757 / 10000000000 : ℝ) + (1 - (1 - ((3 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2) * (110069127 / 312500000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (100050269949502499 / 20480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (174133411072331287 / 5120000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (2099175848831784189 / 20480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (713851404718575269 / 4096000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (5973931839640071749 / 32768000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (9799638785370422241 / 81920000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (15651456312345230093 / 327680000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (3439506746442356719 / 327680000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (999423885139486311 / 1048576000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_3 (u : ℝ) (h0 : (7 / 16 : ℝ) ≤ u) (h1 : u ≤ (1 / 2 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (7 / 16 : ℝ) + (1 / 16 : ℝ) * s :=
    ⟨(u - (7 / 16 : ℝ)) * (16 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_4 ((1 - ((7 / 16 : ℝ) + (1 / 16 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((7 / 16 : ℝ) + (1 / 16 : ℝ) * s)) * Qp ((7 / 16 : ℝ) + (1 / 16 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((7 / 16 : ℝ) + (1 / 16 : ℝ) * s)) * (((7 / 16 : ℝ) + (1 / 16 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((7 / 16 : ℝ) + (1 / 16 : ℝ) * s)) / 2 * (108304247 / 78125000 : ℝ) + (1 - (1 - ((7 / 16 : ℝ) + (1 / 16 : ℝ) * s)) / 2) * (2876823623 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (2954186369256472579 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (255250673140895237 / 81920000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (143566298997842369 / 20480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (2071421484059791 / 256000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (628813808141899 / 128000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (459521519582701 / 320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (80645572768927 / 320000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (46784105749001 / 320000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (411067002209 / 8000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_4 (u : ℝ) (h0 : (1 / 2 : ℝ) ≤ u) (h1 : u ≤ (5 / 8 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 2 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (1 / 2 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_4 ((1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) * (((1 / 2 : ℝ) + (1 / 8 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (108304247 / 78125000 : ℝ) + (1 - (1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2876823623 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (411067002209 / 8000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (150528055311319 / 160000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1250602615942193 / 160000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (4653624701589539 / 160000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1836661550636173 / 32000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (2079882267262469 / 32000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (13612794370470623 / 320000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (9581420594218747 / 640000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (44849953476435427 / 20480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_5 (u : ℝ) (h0 : (5 / 8 : ℝ) ≤ u) (h1 : u ≤ (7 / 8 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (5 / 8 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (5 / 8 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_8 ((1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) * (((5 / 8 : ℝ) + (1 / 4 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (324912741 / 156250000 : ℝ) + (1 - (1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (1335318611 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (5099302100568263 / 4096000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (92854258333208913 / 2560000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1102263367090348077 / 5120000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1504397392371671263 / 2560000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1819738483785806949 / 2048000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (400966716157176027 / 512000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (2008096798606265821 / 5120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (252601285510727001 / 2560000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (173167312364532099 / 20480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_6 (u : ℝ) (h0 : (7 / 8 : ℝ) ≤ u) (h1 : u ≤ (15 / 16 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (7 / 8 : ℝ) + (1 / 16 : ℝ) * s :=
    ⟨(u - (7 / 8 : ℝ)) * (16 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_64 ((1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) * Qp ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) * (((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2 * (6120542171 / 2000000000 : ℝ) + (1 - (1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2) * (30005881 / 625000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (50119658714956519 / 4096000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (495654561148365947 / 5120000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (6782537989062286981 / 20480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (13084624363831229533 / 20480000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (24854965999046473333 / 32768000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1853405089942642133 / 3276800000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (84346037131017773093 / 327680000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (21246223190782958171 / 327680000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (35787780407679991363 / 5242880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_7 (u : ℝ) (h0 : (15 / 16 : ℝ) ≤ u) (h1 : u ≤ (31 / 32 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (15 / 16 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (15 / 16 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_128 ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * (((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (37534182663 / 10000000000 : ℝ) + (1 - (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (59291897 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (37754377498710130243 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (71747174603596539411 / 1310720000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (944802680972727659829 / 5242880000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1755943075486584488933 / 5242880000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (3215143331242273019541 / 8388608000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (5776486997610068575557 / 20971520000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (10121734265128965427189 / 83886080000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (2446795240341977051379 / 83886080000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (3929137601638316633283 / 1342177280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_8 (u : ℝ) (h0 : (31 / 32 : ℝ) ≤ u) (h1 : u ≤ (63 / 64 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (31 / 32 : ℝ) + (1 / 64 : ℝ) * s :=
    ⟨(u - (31 / 32 : ℝ)) * (64 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_256 ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) * Qp ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) * (((31 / 32 : ℝ) + (1 / 64 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2 * (44465654471 / 10000000000 : ℝ) + (1 - (1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2) * (117879701 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (4174315359088412978371 / 1342177280000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (7754400748276298769507 / 335544320000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (99723024439669522854933 / 1342177280000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (180717622209531384076661 / 1342177280000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (321850600011938040590037 / 2147483648000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (560225283580458159256629 / 5368709120000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (944782414965132945369493 / 21474836480000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (217226827623247507522083 / 21474836480000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (323931413161990396406211 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_9 (u : ℝ) (h0 : (63 / 64 : ℝ) ≤ u) (h1 : u ≤ (127 / 128 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (63 / 64 : ℝ) + (1 / 128 : ℝ) * s :=
    ⟨(u - (63 / 64 : ℝ)) * (128 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_512 ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * Qp ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * (((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2 * (51397126279 / 10000000000 : ℝ) + (1 - (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) * (11753487 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (354890519355067420731843 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (129248577086902533032807 / 17179869184000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (8122164628768001189804501 / 343597383680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (14322034322888186355328149 / 343597383680000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (24654987692248358757797717 / 549755813888000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (41041134761529549580581397 / 1374389534720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (12991964342749437027367569 / 1099511627776000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (13499766312533595135104131 / 5497558138880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (16541090983547432690181059 / 87960930222080000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_10 (u : ℝ) (h0 : (127 / 128 : ℝ) ≤ u) (h1 : u ≤ (255 / 256 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (127 / 128 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (127 / 128 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_1024 ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * (((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (58328598087 / 10000000000 : ℝ) + (1 - (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (29340043 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (20481331841380068459209667 / 87960930222080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (36492647665018562005041731 / 21990232555520000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (445950310050757924879000917 / 87960930222080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (30290410951656921308821533 / 3518437208883200000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1235718595062695584461852757 / 140737488355328000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1894735442771859683810960853 / 351843720888320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (2597760800791380677992135509 / 1407374883553280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (390752274155518288724343107 / 1407374883553280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (11311535277981117154536231 / 4503599627370496000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_1_11 (u : ℝ) (h0 : (255 / 256 : ℝ) ≤ u) (h1 : u ≤ (1 : ℝ)) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (255 / 256 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (255 / 256 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_2048 ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s) + (61022643 / 200000000 : ℝ) - ((478529 / 1000 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) * (((255 / 256 : ℝ) + (1 / 256 : ℝ) * s) + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (13052013979 / 2000000000 : ℝ) + (1 - (1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (7329599 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (559082168256987535920322499 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2339960624097168538151997 / 10995116277760000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (3294927185444403852379 / 4294967296000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (127842486849095326123 / 83886080000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (59744749054778097 / 32768000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (6850526434093021 / 5120000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (2974684047490679 / 5120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (136108577846277 / 1024000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (57425406503 / 5000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pw_1 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (478529 / 1000 : ℝ) * ((1 - u) * (u + (199 / 10000 : ℝ))) + (200303 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (61022643 / 200000000 : ℝ) := by
  rcases le_or_gt u (1 / 4 : ℝ) with h' | h
  · exact pc_1_0 u h0 h'
  rcases le_or_gt u (3 / 8 : ℝ) with h' | h
  · exact pc_1_1 u h.le h'
  rcases le_or_gt u (7 / 16 : ℝ) with h' | h
  · exact pc_1_2 u h.le h'
  rcases le_or_gt u (1 / 2 : ℝ) with h' | h
  · exact pc_1_3 u h.le h'
  rcases le_or_gt u (5 / 8 : ℝ) with h' | h
  · exact pc_1_4 u h.le h'
  rcases le_or_gt u (7 / 8 : ℝ) with h' | h
  · exact pc_1_5 u h.le h'
  rcases le_or_gt u (15 / 16 : ℝ) with h' | h
  · exact pc_1_6 u h.le h'
  rcases le_or_gt u (31 / 32 : ℝ) with h' | h
  · exact pc_1_7 u h.le h'
  rcases le_or_gt u (63 / 64 : ℝ) with h' | h
  · exact pc_1_8 u h.le h'
  rcases le_or_gt u (127 / 128 : ℝ) with h' | h
  · exact pc_1_9 u h.le h'
  rcases le_or_gt u (255 / 256 : ℝ) with h' | h
  · exact pc_1_10 u h.le h'
  exact pc_1_11 u h.le h1

private lemma lb_1 : (5298316339 / 1000000000 : ℝ) ≤ Real.log (2 / (1 / 100 : ℝ)) := by
  have hl : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  rw [show (2 : ℝ) / (1 / 100 : ℝ) = 2 ^ 7 / (1 - (9 / 25 : ℝ)) by norm_num, log_dyadic 7 (9 / 25 : ℝ) (by norm_num)]
  have hs := neglog_ge (9 / 25 : ℝ) (by norm_num) (by norm_num) 13
  have hv : (4462860769 / 10000000000 : ℝ) ≤ (∑ i ∈ Finset.range 13, (9 / 25 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) - (9 / 25 : ℝ) ^ (13 + 1) / (1 - (9 / 25 : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  simp only [Nat.cast_ofNat]
  linarith

private theorem band_1 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (hlo : 1 - (1 / 100 : ℝ) < ρ) (hhi : ρ ≤ 1 - (1 / 128 : ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ :=
  band_case hbal hbool hW (478529 / 1000 : ℝ) (200303 / 1000 : ℝ) (61022643 / 200000000 : ℝ) (199 / 10000 : ℝ) (5298316339 / 1000000000 : ℝ) (638477067099055095 / 562949953421312 : ℝ) (1 / 128 : ℝ) (1 / 100 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lb_1 (by unfold Qp; norm_num) (by norm_num) pw_1 hlo hhi


/-! ## Band 2: ε ∈ [3/512, 1/128) -/

private lemma pc_2_0 (u : ℝ) (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (1 / 4 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (0 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (0 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_16 ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((0 : ℝ) + (1 / 4 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) * (((0 : ℝ) + (1 / 4 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (8266790419 / 10000000000 : ℝ) + (1 - (1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (1438411813 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (8695008471608659 / 80000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (48377781783098569 / 64000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (728399293588280107 / 320000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1238410571944670513 / 320000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (259483079178195203 / 64000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (855111821480891111 / 320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (68955796124900141 / 64000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (77244890859587387 / 320000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (7282445265137893 / 320000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_1 (u : ℝ) (h0 : (1 / 4 : ℝ) ≤ u) (h1 : u ≤ (3 / 8 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 4 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (1 / 4 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_11_32 ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) * (((1 / 4 : ℝ) + (1 / 8 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (10678409951 / 10000000000 : ℝ) + (1 - (1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2106069607 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (7657468951091117 / 320000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (106670570080501349 / 640000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (321862335318031891 / 640000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (548537635005493121 / 640000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (5761450682127937 / 6400000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (380614584115445549 / 640000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (307356260506359263 / 1280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (68808250105415047 / 1280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (103246151188394627 / 20480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_2 (u : ℝ) (h0 : (3 / 8 : ℝ) ≤ u) (h1 : u ≤ (1 / 2 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (3 / 8 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (3 / 8 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_4 ((1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) * (((3 / 8 : ℝ) + (1 / 8 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (108304247 / 78125000 : ℝ) + (1 - (1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2876823623 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (71911532840416899 / 20480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (6485663137404367 / 320000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (31066329862368617 / 640000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (7898729150084541 / 128000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (5622780531917669 / 128000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (10690302723668647 / 640000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1803970722333309 / 640000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (100985380809227 / 640000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (1241057041663 / 32000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_3 (u : ℝ) (h0 : (1 / 2 : ℝ) ≤ u) (h1 : u ≤ (5 / 8 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 2 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (1 / 2 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_4 ((1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) * (((1 / 2 : ℝ) + (1 / 8 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (108304247 / 78125000 : ℝ) + (1 - (1 - ((1 / 2 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2876823623 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (1241057041663 / 32000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (296152872522933 / 640000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (3170143164329251 / 640000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (13594445049656473 / 640000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (5794577973913611 / 128000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (6873690654580483 / 128000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (23184183125856443 / 640000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (4164343840824213 / 320000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (39542439450255491 / 20480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_4 (u : ℝ) (h0 : (5 / 8 : ℝ) ≤ u) (h1 : u ≤ (7 / 8 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (5 / 8 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (5 / 8 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_8 ((1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) * (((5 / 8 : ℝ) + (1 / 4 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (324912741 / 156250000 : ℝ) + (1 - (1 - ((5 / 8 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (1335318611 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (4075558717378279 / 4096000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (86612578370860729 / 2560000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1053387666029122941 / 5120000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1453014549985658279 / 2560000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1768525300075006117 / 2048000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (391293371150058291 / 512000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1965253332245889293 / 5120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (247652227269989233 / 2560000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (169772091077396067 / 20480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_5 (u : ℝ) (h0 : (7 / 8 : ℝ) ≤ u) (h1 : u ≤ (15 / 16 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (7 / 8 : ℝ) + (1 / 16 : ℝ) * s :=
    ⟨(u - (7 / 8 : ℝ)) * (16 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_64 ((1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) * Qp ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) * (((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2 * (6120542171 / 2000000000 : ℝ) + (1 - (1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) / 2) * (30005881 / 625000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (49289543193209927 / 4096000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (487796940120109151 / 5120000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (6679409973315619573 / 20480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (12893464089635750189 / 20480000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (24505513765251225589 / 32768000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1828292520406679189 / 3276800000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (83243296312602469669 / 327680000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (20977895773630826843 / 327680000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (35350726749594496579 / 5242880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_6 (u : ℝ) (h0 : (15 / 16 : ℝ) ≤ u) (h1 : u ≤ (31 / 32 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (15 / 16 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (15 / 16 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_128 ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * (((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (37534182663 / 10000000000 : ℝ) + (1 - (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (59291897 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (37298139251697495619 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (70905588836004255763 / 1310720000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (934055779196497487157 / 5242880000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1736605527474247740389 / 5242880000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (3180952061497846716053 / 8388608000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (5717414741081710355781 / 20971520000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (10022895578793237762037 / 83886080000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (2424267354966337368307 / 83886080000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (3895896887070459423939 / 1342177280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_7 (u : ℝ) (h0 : (31 / 32 : ℝ) ≤ u) (h1 : u ≤ (63 / 64 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (31 / 32 : ℝ) + (1 / 64 : ℝ) * s :=
    ⟨(u - (31 / 32 : ℝ)) * (64 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_256 ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) * Qp ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) * (((31 / 32 : ℝ) + (1 / 64 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2 * (44465654471 / 10000000000 : ℝ) + (1 - (1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2) * (117879701 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (4138682881351469493443 / 1342177280000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (7691339242746938156131 / 335544320000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (98957752704681843258389 / 1342177280000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (179427739510802762865013 / 1342177280000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (319763120329774274129621 / 2147483648000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (557056823992317578261557 / 5368709120000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (940502352032425687230869 / 21474836480000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (216604156195266549154339 / 21474836480000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (323911538663727853300163 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_8 (u : ℝ) (h0 : (63 / 64 : ℝ) ≤ u) (h1 : u ≤ (127 / 128 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (63 / 64 : ℝ) + (1 / 128 : ℝ) * s :=
    ⟨(u - (63 / 64 : ℝ)) * (128 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_512 ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * Qp ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * (((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2 * (51397126279 / 10000000000 : ℝ) + (1 - (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) * (11753487 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (354568631938869187668419 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (129273247759499740253031 / 17179869184000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (8134806797349960726411733 / 343597383680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (14369499956582015490925717 / 343597383680000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (24794983259755037153759061 / 549755813888000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (41412657910899346622036501 / 1374389534720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (13177747773887291943762577 / 1099511627776000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (13819079124212382301115523 / 5497558138880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (17289136328861167307383747 / 87960930222080000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_9 (u : ℝ) (h0 : (127 / 128 : ℝ) ≤ u) (h1 : u ≤ (255 / 256 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (127 / 128 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (127 / 128 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_1024 ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * (((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (58328598087 / 10000000000 : ℝ) + (1 - (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (29340043 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (21190939266961173159273411 / 87960930222080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (37962863823690505181856323 / 21990232555520000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (467258581890248602228024661 / 87960930222080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (32053990533298629326632989 / 3518437208883200000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1326888375120692476846903381 / 140737488355328000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (2083146423343254051570017749 / 351843720888320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (2986905239852125779488160597 / 1407374883553280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (505508432437191622288324931 / 1407374883553280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (58663341668623795263318823 / 4503599627370496000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_2_10 (u : ℝ) (h0 : (255 / 256 : ℝ) ≤ u) (h1 : u ≤ (1 : ℝ)) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (255 / 256 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (255 / 256 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_2048 ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s) + (156298287 / 500000000 : ℝ) - ((243447 / 500 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) * (((255 / 256 : ℝ) + (1 / 256 : ℝ) * s) + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (13052013979 / 2000000000 : ℝ) + (1 - (1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (7329599 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (790938962814314304044259267 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (3244811381815720626826301 / 10995116277760000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (4531427812420893193307 / 4294967296000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (176141268773886175659 / 83886080000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (83337606724852601 / 32768000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (39208496725589447 / 20480000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (17809526824161453 / 20480000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (882777159173039 / 4096000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (109164237949 / 5000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pw_2 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (243447 / 500 : ℝ) * ((1 - u) * (u + (255 / 16384 : ℝ))) + (198349 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (156298287 / 500000000 : ℝ) := by
  rcases le_or_gt u (1 / 4 : ℝ) with h' | h
  · exact pc_2_0 u h0 h'
  rcases le_or_gt u (3 / 8 : ℝ) with h' | h
  · exact pc_2_1 u h.le h'
  rcases le_or_gt u (1 / 2 : ℝ) with h' | h
  · exact pc_2_2 u h.le h'
  rcases le_or_gt u (5 / 8 : ℝ) with h' | h
  · exact pc_2_3 u h.le h'
  rcases le_or_gt u (7 / 8 : ℝ) with h' | h
  · exact pc_2_4 u h.le h'
  rcases le_or_gt u (15 / 16 : ℝ) with h' | h
  · exact pc_2_5 u h.le h'
  rcases le_or_gt u (31 / 32 : ℝ) with h' | h
  · exact pc_2_6 u h.le h'
  rcases le_or_gt u (63 / 64 : ℝ) with h' | h
  · exact pc_2_7 u h.le h'
  rcases le_or_gt u (127 / 128 : ℝ) with h' | h
  · exact pc_2_8 u h.le h'
  rcases le_or_gt u (255 / 256 : ℝ) with h' | h
  · exact pc_2_9 u h.le h'
  exact pc_2_10 u h.le h1

private lemma lb_2 : (6931471803 / 1250000000 : ℝ) ≤ Real.log (2 / (1 / 128 : ℝ)) := by
  have hl : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  rw [show (2 : ℝ) / (1 / 128 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith

private theorem band_2 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (hlo : 1 - (1 / 128 : ℝ) < ρ) (hhi : ρ ≤ 1 - (3 / 512 : ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ :=
  band_case hbal hbool hW (243447 / 500 : ℝ) (198349 / 1000 : ℝ) (156298287 / 500000000 : ℝ) (255 / 16384 : ℝ) (6931471803 / 1250000000 : ℝ) (10501656514687409963805 / 9223372036854775808 : ℝ) (3 / 512 : ℝ) (1 / 128 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lb_2 (by unfold Qp; norm_num) (by norm_num) pw_2 hlo hhi


/-! ## Band 3: ε ∈ [1/256, 3/512) -/

private lemma pc_3_0 (u : ℝ) (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (1 / 4 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (0 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (0 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_16 ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((0 : ℝ) + (1 / 4 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) * (((0 : ℝ) + (1 / 4 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (8266790419 / 10000000000 : ℝ) + (1 - (1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (1438411813 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (167460911758622129 / 1280000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (936549786378330339 / 1024000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (14189939126275883417 / 5120000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (24313151421861971803 / 5120000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (5144261507793044193 / 1024000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (17167530080482381741 / 5120000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1407834556979258671 / 1024000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (1614369785586113097 / 5120000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (157536419525232083 / 5120000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_1 (u : ℝ) (h0 : (1 / 4 : ℝ) ≤ u) (h1 : u ≤ (3 / 8 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 4 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (1 / 4 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_11_32 ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) * (((1 / 4 : ℝ) + (1 / 8 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (10678409951 / 10000000000 : ℝ) + (1 - (1 - ((1 / 4 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2106069607 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (162622745741270227 / 5120000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2290423432130747519 / 10240000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (7000892279654099921 / 10240000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (12117154282451167051 / 10240000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (518780196435956713 / 409600000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (8773207974674601469 / 10240000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (3652767505080659339 / 10240000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (852512814456415841 / 10240000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (169776622207100557 / 20480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_2 (u : ℝ) (h0 : (3 / 8 : ℝ) ≤ u) (h1 : u ≤ (1 / 2 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (3 / 8 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (3 / 8 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_17_64 ((1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) * (((3 / 8 : ℝ) + (1 / 8 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (828543881 / 625000000 : ℝ) + (1 - (1 - ((3 / 8 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (3087360583 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (158609387167477389 / 20480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (500878397560422919 / 10240000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1347667877363433237 / 10240000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (400599426024904503 / 2048000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (355718747786794639 / 2048000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (948012759669834597 / 10240000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (285339249096245319 / 10240000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (40325422387878097 / 10240000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (65407263605181 / 512000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_3 (u : ℝ) (h0 : (1 / 2 : ℝ) ≤ u) (h1 : u ≤ (9 / 16 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 2 : ℝ) + (1 / 16 : ℝ) * s :=
    ⟨(u - (1 / 2 : ℝ)) * (16 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_15_64 ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) * Qp ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) * (((1 / 2 : ℝ) + (1 / 16 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2 * (14508329359 / 10000000000 : ℝ) + (1 - (1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2) * (2136507 / 8000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (311468304049841 / 2560000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (8026162293059983 / 20480000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (6258915944255497 / 20480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (6153137725602107 / 20480000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1729010490634661 / 819200000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (95163958306034333 / 20480000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (23142067004707087 / 5120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (172337399526920623 / 81920000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (2018154368553506947 / 5242880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_4 (u : ℝ) (h0 : (9 / 16 : ℝ) ≤ u) (h1 : u ≤ (13 / 16 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (9 / 16 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (9 / 16 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_13_64 ((1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) * (((9 / 16 : ℝ) + (1 / 4 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (15939340407 / 10000000000 : ℝ) + (1 - (1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (2270581093 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (1974737669508454531 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (7054580779148264623 / 655360000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (19387108599709554601 / 262144000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (150228124523213943649 / 655360000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (201800640543661364293 / 524288000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (242751375138015034937 / 655360000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (262444822196899955581 / 1310720000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (1418038323848235007 / 26214400000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (26376984404751935267 / 5242880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_5 (u : ℝ) (h0 : (13 / 16 : ℝ) ≤ u) (h1 : u ≤ (15 / 16 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (13 / 16 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (13 / 16 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_16 ((1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) * (((13 / 16 : ℝ) + (1 / 8 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (108304247 / 39062500 : ℝ) + (1 - (1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (645385743 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (58802713841734412067 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (63502083537862981313 / 655360000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (465102747558761166413 / 1310720000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (94295493611300980227 / 131072000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (461574987623506448357 / 524288000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (433160209527343933079 / 655360000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (383811850461376730301 / 1310720000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (44415173186079709289 / 655360000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (6045697898496343207 / 1048576000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_6 (u : ℝ) (h0 : (15 / 16 : ℝ) ≤ u) (h1 : u ≤ (31 / 32 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (15 / 16 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (15 / 16 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_128 ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * (((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (37534182663 / 10000000000 : ℝ) + (1 - (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (59291897 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (38069674390900256579 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (72563945203711453683 / 1310720000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (959239295834621722037 / 5242880000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1791610660210943138149 / 5242880000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (3301648614852131367573 / 8388608000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (5983000601472067370821 / 20971520000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (10608093162777527216117 / 83886080000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (2608514155831441619187 / 83886080000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (4301708531591282453699 / 1342177280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_7 (u : ℝ) (h0 : (31 / 32 : ℝ) ≤ u) (h1 : u ≤ (63 / 64 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (31 / 32 : ℝ) + (1 / 64 : ℝ) * s :=
    ⟨(u - (31 / 32 : ℝ)) * (64 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_256 ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) * Qp ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) * (((31 / 32 : ℝ) + (1 / 64 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2 * (44465654471 / 10000000000 : ℝ) + (1 - (1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2) * (117879701 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (4507510327226467642563 / 1342177280000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (8410465359217827075171 / 335544320000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (108788676904726784816149 / 1342177280000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (198661027896517639362933 / 1342177280000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (357462822765894013890261 / 2147483648000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (631102971580817031312437 / 5368709120000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1086249115415704540391829 / 21474836480000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (257679074584786206360099 / 21474836480000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (405133623302081423174083 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_8 (u : ℝ) (h0 : (63 / 64 : ℝ) ≤ u) (h1 : u ≤ (127 / 128 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (63 / 64 : ℝ) + (1 / 128 : ℝ) * s :=
    ⟨(u - (63 / 64 : ℝ)) * (128 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_512 ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * Qp ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * (((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2 * (51397126279 / 10000000000 : ℝ) + (1 - (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) * (11753487 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (431120644767894777981379 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (158291025696913025076071 / 17179869184000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (10055283280470144072874453 / 343597383680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (17991804840014969001550997 / 343597383680000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (31608072585386277810409301 / 549755813888000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (54187347128452815206136341 / 1374389534720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (17951648266929202285722257 / 1099511627776000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (20165573236450326944371843 / 5497558138880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (29048598739133567760524227 / 87960930222080000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_9 (u : ℝ) (h0 : (127 / 128 : ℝ) ≤ u) (h1 : u ≤ (255 / 256 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (127 / 128 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (127 / 128 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_1024 ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * (((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (58328598087 / 10000000000 : ℝ) + (1 - (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (29340043 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (32356030262330086945907651 / 87960930222080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (58456187148383095224664643 / 21990232555520000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (728541498701394097400898901 / 87960930222080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (50914128026632812506347549 / 3518437208883200000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (2168140103569859054126862421 / 140737488355328000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (3562878880527162522718397909 / 351843720888320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (5542306740232414314961845077 / 1407374883553280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (1120598910104071933331355971 / 1407374883553280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (258858819237674606900751143 / 4503599627370496000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_3_10 (u : ℝ) (h0 : (255 / 256 : ℝ) ≤ u) (h1 : u ≤ (1 : ℝ)) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (255 / 256 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (255 / 256 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_1024 ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s) + (188019093 / 1000000000 : ℝ) - ((277873 / 500 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) * (((255 / 256 : ℝ) + (1 / 256 : ℝ) * s) + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (108304247 / 15625000 : ℝ) + (1 - (1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (2443793 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (563358256785531863226374083 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2475543296526663946021949 / 10995116277760000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (3647884772176433493083 / 4294967296000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (148374077935574174891 / 83886080000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (146319041040452473 / 65536000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (573640677547565573 / 327680000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (272313763943223127 / 327680000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (14233838235009341 / 65536000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (29581520119 / 1250000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pw_3 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (277873 / 500 : ℝ) * ((1 - u) * (u + (3063 / 262144 : ℝ))) + (84067 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (188019093 / 1000000000 : ℝ) := by
  rcases le_or_gt u (1 / 4 : ℝ) with h' | h
  · exact pc_3_0 u h0 h'
  rcases le_or_gt u (3 / 8 : ℝ) with h' | h
  · exact pc_3_1 u h.le h'
  rcases le_or_gt u (1 / 2 : ℝ) with h' | h
  · exact pc_3_2 u h.le h'
  rcases le_or_gt u (9 / 16 : ℝ) with h' | h
  · exact pc_3_3 u h.le h'
  rcases le_or_gt u (13 / 16 : ℝ) with h' | h
  · exact pc_3_4 u h.le h'
  rcases le_or_gt u (15 / 16 : ℝ) with h' | h
  · exact pc_3_5 u h.le h'
  rcases le_or_gt u (31 / 32 : ℝ) with h' | h
  · exact pc_3_6 u h.le h'
  rcases le_or_gt u (63 / 64 : ℝ) with h' | h
  · exact pc_3_7 u h.le h'
  rcases le_or_gt u (127 / 128 : ℝ) with h' | h
  · exact pc_3_8 u h.le h'
  rcases le_or_gt u (255 / 256 : ℝ) with h' | h
  · exact pc_3_9 u h.le h'
  exact pc_3_10 u h.le h1

private lemma lb_3 : (7291073961 / 1250000000 : ℝ) ≤ Real.log (2 / (3 / 512 : ℝ)) := by
  have hl : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  rw [show (2 : ℝ) / (3 / 512 : ℝ) = 2 ^ 8 / (1 - (1 / 4 : ℝ)) by norm_num, log_dyadic 8 (1 / 4 : ℝ) (by norm_num)]
  have hs := neglog_ge (1 / 4 : ℝ) (by norm_num) (by norm_num) 10
  have hv : (179801079 / 625000000 : ℝ) ≤ (∑ i ∈ Finset.range 10, (1 / 4 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) - (1 / 4 : ℝ) ^ (10 + 1) / (1 - (1 / 4 : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  simp only [Nat.cast_ofNat]
  linarith

private theorem band_3 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (hlo : 1 - (3 / 512 : ℝ) < ρ) (hhi : ρ ≤ 1 - (1 / 256 : ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ :=
  band_case hbal hbool hW (277873 / 500 : ℝ) (84067 / 500 : ℝ) (188019093 / 1000000000 : ℝ) (3063 / 262144 : ℝ) (7291073961 / 1250000000 : ℝ) (82364776830842456055 / 72057594037927936 : ℝ) (1 / 256 : ℝ) (3 / 512 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lb_3 (by unfold Qp; norm_num) (by norm_num) pw_3 hlo hhi


/-! ## Band 4: ε ∈ [1/512, 1/256) -/

private lemma pc_4_0 (u : ℝ) (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (1 / 4 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (0 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (0 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_16 ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((0 : ℝ) + (1 / 4 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) * (((0 : ℝ) + (1 / 4 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (8266790419 / 10000000000 : ℝ) + (1 - (1 - ((0 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (1438411813 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (99901411349118329 / 640000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (561237260593956539 / 512000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (8549736929687226017 / 2560000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (14746425357960425203 / 2560000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (3145787654136599593 / 512000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (10607633635132371541 / 2560000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (881674541371834471 / 512000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (1029433421757759697 / 2560000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (103024813631969483 / 2560000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_1 (u : ℝ) (h0 : (1 / 4 : ℝ) ≤ u) (h1 : u ≤ (1 / 2 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 4 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (1 / 4 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_19_64 ((1 - ((1 / 4 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 4 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((1 / 4 : ℝ) + (1 / 4 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((1 / 4 : ℝ) + (1 / 4 : ℝ) * s)) * (((1 / 4 : ℝ) + (1 / 4 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((1 / 4 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (12144449757 / 10000000000 : ℝ) + (1 - (1 - ((1 / 4 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (110069127 / 312500000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (100982016426707659 / 2560000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (125769971706263443 / 512000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1661486086021406053 / 2560000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (2411952719366403707 / 2560000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (415280819172498827 / 512000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1060724094013586909 / 2560000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (59854367133717851 / 512000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (37045001237252873 / 2560000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (213643803431801 / 1280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_2 (u : ℝ) (h0 : (1 / 2 : ℝ) ≤ u) (h1 : u ≤ (17 / 32 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 2 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (1 / 2 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_4 ((1 - ((1 / 2 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 2 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((1 / 2 : ℝ) + (1 / 32 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 32 : ℝ) * s)) * (((1 / 2 : ℝ) + (1 / 32 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (108304247 / 78125000 : ℝ) + (1 - (1 - ((1 / 2 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (2876823623 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (229637848570853 / 256000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (123490558236646663 / 20480000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (356535236857815921 / 20480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (574388666024737043 / 20480000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (112020596243616811 / 4096000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (133535133134132103 / 8192000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (7402666108459825297 / 1310720000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (10257484127378895827 / 10485760000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (70470983783562941763 / 1342177280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_3 (u : ℝ) (h0 : (17 / 32 : ℝ) ≤ u) (h1 : u ≤ (9 / 16 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (17 / 32 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (17 / 32 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_32 ((1 - ((17 / 32 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((17 / 32 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((17 / 32 : ℝ) + (1 / 32 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((17 / 32 : ℝ) + (1 / 32 : ℝ) * s)) * (((17 / 32 : ℝ) + (1 / 32 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((17 / 32 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (15198262227 / 10000000000 : ℝ) + (1 - (1 - ((17 / 32 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (1234301839 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (62873451816608404803 / 1342177280000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (15273635139449616043 / 83886080000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (19562646726528404677 / 83886080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (3825438996683471133 / 20971520000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (850648286579121649 / 1677721600000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (5865251572877572493 / 5242880000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (6039577101521346213 / 5242880000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (738319208291531803 / 1310720000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (563372512739499907 / 5242880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_4 (u : ℝ) (h0 : (9 / 16 : ℝ) ≤ u) (h1 : u ≤ (13 / 16 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (9 / 16 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (9 / 16 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_13_64 ((1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) * (((9 / 16 : ℝ) + (1 / 4 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (15939340407 / 10000000000 : ℝ) + (1 - (1 - ((9 / 16 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (2270581093 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (42435267286310787 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2628308183660538671 / 655360000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (10951276343454923177 / 262144000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (103116248369081711073 / 655360000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (156018587756670056261 / 524288000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (204561683958164651449 / 655360000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (238110030864190496637 / 1310720000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (1393939162444986239 / 26214400000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (29543073416405133859 / 5242880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_5 (u : ℝ) (h0 : (13 / 16 : ℝ) ≤ u) (h1 : u ≤ (15 / 16 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (13 / 16 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (13 / 16 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_16 ((1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) * (((13 / 16 : ℝ) + (1 / 8 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (108304247 / 39062500 : ℝ) + (1 - (1 - ((13 / 16 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (645385743 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (55418240051952167459 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (60135988682051004801 / 655360000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (443234370665869207501 / 1310720000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (90573802564280963779 / 131072000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (447792088606198242789 / 524288000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (425768501287827604183 / 655360000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (384376967559652278077 / 1310720000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (45856255614089341353 / 655360000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (6650717082892323239 / 1048576000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_6 (u : ℝ) (h0 : (15 / 16 : ℝ) ≤ u) (h1 : u ≤ (31 / 32 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (15 / 16 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (15 / 16 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_128 ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * (((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (37534182663 / 10000000000 : ℝ) + (1 - (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (59291897 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (39510714225118703683 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (75527346741387150291 / 1310720000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1002256832171424708149 / 5242880000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1881488379783235577573 / 5242880000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (3490654982354089180821 / 8388608000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (6382646462310728866117 / 20971520000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (11456913674364341944309 / 83886080000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (2866974681470386323699 / 83886080000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (4854088935091738569923 / 1342177280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_7 (u : ℝ) (h0 : (31 / 32 : ℝ) ≤ u) (h1 : u ≤ (63 / 64 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (31 / 32 : ℝ) + (1 / 64 : ℝ) * s :=
    ⟨(u - (31 / 32 : ℝ)) * (64 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_256 ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) * Qp ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) * (((31 / 32 : ℝ) + (1 / 64 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2 * (44465654471 / 10000000000 : ℝ) + (1 - (1 - ((31 / 32 : ℝ) + (1 / 64 : ℝ) * s)) / 2) * (117879701 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (5018315179139828346051 / 1342177280000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (9404754570072470996067 / 335544320000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (122351289108042714903573 / 1342177280000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (225121479111771329927541 / 1342177280000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (409154379425485055798997 / 2147483648000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (732227794581846436688949 / 5368709120000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1284382983228817994262933 / 21474836480000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (313227329462365662642723 / 21474836480000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (514336319746254417521091 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_8 (u : ℝ) (h0 : (63 / 64 : ℝ) ≤ u) (h1 : u ≤ (127 / 128 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (63 / 64 : ℝ) + (1 / 128 : ℝ) * s :=
    ⟨(u - (63 / 64 : ℝ)) * (128 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_512 ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * Qp ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * (((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2 * (51397126279 / 10000000000 : ℝ) + (1 - (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) * (11753487 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (535073509702035200633283 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (197899961520833130859367 / 17179869184000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (12691457287452467048282581 / 343597383680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (22994456272174326093522069 / 343597383680000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (41080395125252174276661077 / 549755813888000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (72078857237594492703259157 / 1374389534720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (24692128593676035110419089 / 1099511627776000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (29207697352397759302292611 / 5497558138880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (45973237901721511978787779 / 87960930222080000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_9 (u : ℝ) (h0 : (127 / 128 : ℝ) ≤ u) (h1 : u ≤ (255 / 256 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (127 / 128 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (127 / 128 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_1024 ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * (((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (58328598087 / 10000000000 : ℝ) + (1 - (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (29340043 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (48612510580681333228889027 / 87960930222080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (88794062838047181731398211 / 21990232555520000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1122923174524677783665960277 / 87960930222080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (80044983820056358221215773 / 3518437208883200000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (3504109401325175520553439317 / 140737488355328000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (5994491335618267096937883093 / 351843720888320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (9926521056399953306133478229 / 1407374883553280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (2236840455526144903018297667 / 1407374883553280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (650986612221829847659260711 / 4503599627370496000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_4_10 (u : ℝ) (h0 : (255 / 256 : ℝ) ≤ u) (h1 : u ≤ (1 : ℝ)) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (255 / 256 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (255 / 256 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_2048 ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s) + (40010309 / 500000000 : ℝ) - ((632193 / 1000 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) * (((255 / 256 : ℝ) + (1 / 256 : ℝ) * s) + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (1191346717 / 156250000 : ℝ) + (1 - (1 - ((255 / 256 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (2442599 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (56027122349306733729142723 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (627648979184012988460093 / 10995116277760000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (6547496733025192347079 / 21474836480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (64571624476242751403 / 83886080000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1125559633074083 / 1024000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (153746342591694829 / 163840000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (77557227813234767 / 163840000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (21164254808749177 / 163840000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (9048058421 / 625000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pw_4 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (632193 / 1000 : ℝ) * ((1 - u) * (u + (511 / 65536 : ℝ))) + (16771 / 125 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (40010309 / 500000000 : ℝ) := by
  rcases le_or_gt u (1 / 4 : ℝ) with h' | h
  · exact pc_4_0 u h0 h'
  rcases le_or_gt u (1 / 2 : ℝ) with h' | h
  · exact pc_4_1 u h.le h'
  rcases le_or_gt u (17 / 32 : ℝ) with h' | h
  · exact pc_4_2 u h.le h'
  rcases le_or_gt u (9 / 16 : ℝ) with h' | h
  · exact pc_4_3 u h.le h'
  rcases le_or_gt u (13 / 16 : ℝ) with h' | h
  · exact pc_4_4 u h.le h'
  rcases le_or_gt u (15 / 16 : ℝ) with h' | h
  · exact pc_4_5 u h.le h'
  rcases le_or_gt u (31 / 32 : ℝ) with h' | h
  · exact pc_4_6 u h.le h'
  rcases le_or_gt u (63 / 64 : ℝ) with h' | h
  · exact pc_4_7 u h.le h'
  rcases le_or_gt u (127 / 128 : ℝ) with h' | h
  · exact pc_4_8 u h.le h'
  rcases le_or_gt u (255 / 256 : ℝ) with h' | h
  · exact pc_4_9 u h.le h'
  exact pc_4_10 u h.le h1

private lemma lb_4 : (62383246227 / 10000000000 : ℝ) ≤ Real.log (2 / (1 / 256 : ℝ)) := by
  have hl : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  rw [show (2 : ℝ) / (1 / 256 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith

private theorem band_4 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (hlo : 1 - (1 / 256 : ℝ) < ρ) (hhi : ρ ≤ 1 - (1 / 512 : ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ :=
  band_case hbal hbool hW (632193 / 1000 : ℝ) (16771 / 125 : ℝ) (40010309 / 500000000 : ℝ) (511 / 65536 : ℝ) (62383246227 / 10000000000 : ℝ) (10583913849479768346615 / 9223372036854775808 : ℝ) (1 / 512 : ℝ) (1 / 256 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lb_4 (by unfold Qp; norm_num) (by norm_num) pw_4 hlo hhi


/-! ## Band 5: ε ∈ [1/2048, 1/512) -/

private lemma pc_5_0 (u : ℝ) (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (1 / 2 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (0 : ℝ) + (1 / 2 : ℝ) * s :=
    ⟨(u - (0 : ℝ)) * (2 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_11_32 ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) * Qp ((0 : ℝ) + (1 / 2 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) * (((0 : ℝ) + (1 / 2 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2 * (10678409951 / 10000000000 : ℝ) + (1 - (1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2) * (2106069607 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (92792957718242827 / 512000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (5669147851390329657 / 5120000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (14576112398624316039 / 5120000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (20368625834764956557 / 5120000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (3325245518070320259 / 1024000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1576956301959521103 / 1024000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (2004908073656964997 / 5120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (213328854975750639 / 5120000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (526411113331767 / 5120000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_1 (u : ℝ) (h0 : (1 / 2 : ℝ) ≤ u) (h1 : u ≤ (9 / 16 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 2 : ℝ) + (1 / 16 : ℝ) * s :=
    ⟨(u - (1 / 2 : ℝ)) * (16 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_32 ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) * Qp ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) * (((1 / 2 : ℝ) + (1 / 16 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2 * (15198262227 / 10000000000 : ℝ) + (1 - (1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2) * (1234301839 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (9198933123771959 / 5120000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (91207822001297589 / 8192000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1197505950320496799 / 40960000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1724558931236571581 / 40960000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (293974293583037391 / 8192000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (743756450240227547 / 40960000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (42260106462486803 / 8192000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (59033151375763593 / 81920000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (205011398021726723 / 5242880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_2 (u : ℝ) (h0 : (9 / 16 : ℝ) ≤ u) (h1 : u ≤ (37 / 64 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (9 / 16 : ℝ) + (1 / 64 : ℝ) * s :=
    ⟨(u - (9 / 16 : ℝ)) * (64 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_32 ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) * Qp ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) * (((9 / 16 : ℝ) + (1 / 64 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2 * (15198262227 / 10000000000 : ℝ) + (1 - (1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2) * (1234301839 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (205011398021726723 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (552791779102524871 / 2621440000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (383201876694898117 / 838860800000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (20969889796928478473 / 41943040000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (39051473635798659109 / 134217728000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (73584259336168382929 / 671088640000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (344129347605289220813 / 5368709120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (87730110100373786579 / 2147483648000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (3561653253766038433891 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_3 (u : ℝ) (h0 : (37 / 64 : ℝ) ≤ u) (h1 : u ≤ (45 / 64 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (37 / 64 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (37 / 64 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_13_64 ((1 - ((37 / 64 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((37 / 64 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((37 / 64 : ℝ) + (1 / 8 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((37 / 64 : ℝ) + (1 / 8 : ℝ) * s)) * (((37 / 64 : ℝ) + (1 / 8 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((37 / 64 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (15939340407 / 10000000000 : ℝ) + (1 - (1 - ((37 / 64 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2270581093 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (3335706845838440149091 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (41822902514826757263259 / 42949672960000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (938056223923008645641989 / 85899345920000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (380966777842331623088233 / 8589934592000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (3133509533359860710240341 / 34359738368000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (4558809817214741430039517 / 42949672960000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (6109207161820425274838693 / 85899345920000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (1100899139448291034948267 / 42949672960000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (264688243875591495412487 / 68719476736000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_4 (u : ℝ) (h0 : (45 / 64 : ℝ) ≤ u) (h1 : u ≤ (61 / 64 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (45 / 64 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (45 / 64 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_32 ((1 - ((45 / 64 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((45 / 64 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((45 / 64 : ℝ) + (1 / 4 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((45 / 64 : ℝ) + (1 / 4 : ℝ) * s)) * (((45 / 64 : ℝ) + (1 / 4 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((45 / 64 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (23671239047 / 10000000000 : ℝ) + (1 - (1 - ((45 / 64 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (98440699 / 1000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (1151658797053365182043939 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2058272529911020947570707 / 42949672960000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (823881392805637979667293 / 3435973836800000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (25941139115489964850369701 / 42949672960000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (29631180663521192709057077 / 34359738368000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (30714721511803633067744453 / 42949672960000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (28069339458898285926431829 / 85899345920000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (582021100268518608146263 / 8589934592000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (864899534035461306258083 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_5 (u : ℝ) (h0 : (61 / 64 : ℝ) ≤ u) (h1 : u ≤ (63 / 64 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (61 / 64 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (61 / 64 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_64 ((1 - ((61 / 64 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((61 / 64 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((61 / 64 : ℝ) + (1 / 32 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((61 / 64 : ℝ) + (1 / 32 : ℝ) * s)) * (((61 / 64 : ℝ) + (1 / 32 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((61 / 64 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (324912741 / 78125000 : ℝ) + (1 - (1 - ((61 / 64 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (6299361 / 400000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (2134443512039071317430947 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (1998706800733683041766241 / 42949672960000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (2587477372631957086604649 / 17179869184000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (11777366456148138597120303 / 42949672960000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (10507771808580799769029861 / 34359738368000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (9125428498149005276876919 / 42949672960000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (7627101057254917230036477 / 85899345920000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (171699764253614466618101 / 8589934592000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (609891330882501830863299 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_6 (u : ℝ) (h0 : (63 / 64 : ℝ) ≤ u) (h1 : u ≤ (127 / 128 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (63 / 64 : ℝ) + (1 / 128 : ℝ) * s :=
    ⟨(u - (63 / 64 : ℝ)) * (128 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_512 ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * Qp ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * (((63 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2 * (51397126279 / 10000000000 : ℝ) + (1 - (1 - ((63 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) * (11753487 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (679716729770897310837187 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (253363742472397879970663 / 17179869184000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (16408194731470432838154709 / 343597383680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (30100113260481204377429141 / 343597383680000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (54643346393315984252800853 / 549755813888000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (97922580538438539472189973 / 1374389534720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (34522564692626752544651921 / 1099511627776000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (42535127852812536674997379 / 5497558138880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (71212623828454365943227331 / 87960930222080000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_7 (u : ℝ) (h0 : (127 / 128 : ℝ) ≤ u) (h1 : u ≤ (255 / 256 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (127 / 128 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (127 / 128 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_1024 ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * (((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (58328598087 / 10000000000 : ℝ) + (1 - (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (29340043 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (73087839577867064055358403 / 87960930222080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (135168022812818538296115779 / 21990232555520000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1736201211351605864336909653 / 87960930222080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (126239944096983376576083997 / 3518437208883200000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (5670958759528287273356464213 / 140737488355328000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (10043323696374256752663160277 / 351843720888320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (17456314977883953877822487381 / 1407374883553280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (4226493322020005129283287363 / 1407374883553280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (1382373818535602415906794279 / 4503599627370496000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_8 (u : ℝ) (h0 : (255 / 256 : ℝ) ≤ u) (h1 : u ≤ (511 / 512 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (255 / 256 : ℝ) + (1 / 512 : ℝ) * s :=
    ⟨(u - (255 / 256 : ℝ)) * (512 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_2048 ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) * Qp ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) * (((255 / 256 : ℝ) + (1 / 512 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2 * (13052013979 / 2000000000 : ℝ) + (1 - (1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2) * (7329599 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (7151027528828310982005348291 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (13124961558695233682120643779 / 5629499534213120000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (167136683379995592051323976789 / 22517998136852480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (300780425251478599641513584469 / 22517998136852480000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (106807861152842634676770826769 / 7205759403792793600000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (931962411568285531279957900629 / 90071992547409920000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1589542623975573890782510770261 / 360287970189639680000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (375144869456096320470829597379 / 360287970189639680000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (591036853608046757689468764099 / 5764607523034234880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_9 (u : ℝ) (h0 : (511 / 512 : ℝ) ≤ u) (h1 : u ≤ (1023 / 1024 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (511 / 512 : ℝ) + (1 / 1024 : ℝ) * s :=
    ⟨(u - (511 / 512 : ℝ)) * (1024 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_4096 ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) * Qp ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) * (((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2 * (72191541703 / 10000000000 : ℝ) + (1 - (1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2) * (1832397 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (621449461073691975232277823427 / 5764607523034234880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (1130191803162704910215213365699 / 1441151880758558720000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (14236157704880288073295290886741 / 5764607523034234880000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (25281990237002150877903285010517 / 5764607523034234880000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (44148761230253672435755072198229 / 9223372036854775808000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (75397888722245424518505244453973 / 23058430092136939520000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (124858004490461118574273784726101 / 92233720368547758080000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (28223317433000398208474608113091 / 92233720368547758080000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (41466561090689613991288140566467 / 1475739525896764129280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_5_10 (u : ℝ) (h0 : (1023 / 1024 : ℝ) ≤ u) (h1 : u ≤ (1 : ℝ)) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1023 / 1024 : ℝ) + (1 / 1024 : ℝ) * s :=
    ⟨(u - (1023 / 1024 : ℝ)) * (1024 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_8192 ((1 - ((1023 / 1024 : ℝ) + (1 / 1024 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1023 / 1024 : ℝ) + (1 / 1024 : ℝ) * s)) * Qp ((1023 / 1024 : ℝ) + (1 / 1024 : ℝ) * s) + (15255783 / 1000000000 : ℝ) - ((143779 / 200 : ℝ) * ((1 - ((1023 / 1024 : ℝ) + (1 / 1024 : ℝ) * s)) * (((1023 / 1024 : ℝ) + (1 / 1024 : ℝ) * s) + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * ((1 - ((1023 / 1024 : ℝ) + (1 / 1024 : ℝ) * s)) / 2 * (1407955211 / 156250000 : ℝ) + (1 - (1 - ((1023 / 1024 : ℝ) + (1 / 1024 : ℝ) * s)) / 2) * (1220853 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (856880257272321147530614375207 / 295147905179352825856000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (4584122712281352730816184381 / 180143985094819840000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (8385713498924936052377799 / 87960930222080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (17196903363893831111083 / 85899345920000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (2167555645911555617 / 8388608000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (110212826401354983 / 524288000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (276163474345223041 / 2621440000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (77952971839159607 / 2621440000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (36177576069 / 10000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pw_5 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (143779 / 200 : ℝ) * ((1 - u) * (u + (1023 / 262144 : ℝ))) + (95327 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (15255783 / 1000000000 : ℝ) := by
  rcases le_or_gt u (1 / 2 : ℝ) with h' | h
  · exact pc_5_0 u h0 h'
  rcases le_or_gt u (9 / 16 : ℝ) with h' | h
  · exact pc_5_1 u h.le h'
  rcases le_or_gt u (37 / 64 : ℝ) with h' | h
  · exact pc_5_2 u h.le h'
  rcases le_or_gt u (45 / 64 : ℝ) with h' | h
  · exact pc_5_3 u h.le h'
  rcases le_or_gt u (61 / 64 : ℝ) with h' | h
  · exact pc_5_4 u h.le h'
  rcases le_or_gt u (63 / 64 : ℝ) with h' | h
  · exact pc_5_5 u h.le h'
  rcases le_or_gt u (127 / 128 : ℝ) with h' | h
  · exact pc_5_6 u h.le h'
  rcases le_or_gt u (255 / 256 : ℝ) with h' | h
  · exact pc_5_7 u h.le h'
  rcases le_or_gt u (511 / 512 : ℝ) with h' | h
  · exact pc_5_8 u h.le h'
  rcases le_or_gt u (1023 / 1024 : ℝ) with h' | h
  · exact pc_5_9 u h.le h'
  exact pc_5_10 u h.le h1

private lemma lb_5 : (6931471803 / 1000000000 : ℝ) ≤ Real.log (2 / (1 / 512 : ℝ)) := by
  have hl : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  rw [show (2 : ℝ) / (1 / 512 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith

private theorem band_5 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (hlo : 1 - (1 / 512 : ℝ) < ρ) (hhi : ρ ≤ 1 - (1 / 2048 : ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ :=
  band_case hbal hbool hW (143779 / 200 : ℝ) (95327 / 1000 : ℝ) (15255783 / 1000000000 : ℝ) (1023 / 262144 : ℝ) (6931471803 / 1000000000 : ℝ) (173915409641072491084529655 / 151115727451828646838272 : ℝ) (1 / 2048 : ℝ) (1 / 512 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lb_5 (by unfold Qp; norm_num) (by norm_num) pw_5 hlo hhi


/-! ## Band 6: ε ∈ [1/16384, 1/2048) -/

private lemma pc_6_0 (u : ℝ) (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (1 / 2 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (0 : ℝ) + (1 / 2 : ℝ) * s :=
    ⟨(u - (0 : ℝ)) * (2 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_8 ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) * Qp ((0 : ℝ) + (1 / 2 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) * (((0 : ℝ) + (1 / 2 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2 * (9808295431 / 10000000000 : ℝ) + (1 - (1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2) * (2350021199 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (4222578066942568209 / 20480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (51871342966316247551 / 40960000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (134292439575429913153 / 40960000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (37877035731501183951 / 8192000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (31310562821038003301 / 8192000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (75640001030798106653 / 40960000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (19848381948722100051 / 40960000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (2278609697727184793 / 40960000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (279204712962341 / 327680000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_1 (u : ℝ) (h0 : (1 / 2 : ℝ) ≤ u) (h1 : u ≤ (9 / 16 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 2 : ℝ) + (1 / 16 : ℝ) * s :=
    ⟨(u - (1 / 2 : ℝ)) * (16 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_15_64 ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) * Qp ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) * (((1 / 2 : ℝ) + (1 / 16 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2 * (14508329359 / 10000000000 : ℝ) + (1 - (1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2) * (2136507 / 8000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (129069849451235089 / 40960000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (6717563200673250607 / 327680000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (18720712447636094313 / 327680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (29040520025831623003 / 327680000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1089004314819552869 / 13107200000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (15617962269450491757 / 327680000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (5254931195161213067 / 327680000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (915609536805667573 / 327680000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (933515570854041843 / 5242880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_2 (u : ℝ) (h0 : (9 / 16 : ℝ) ≤ u) (h1 : u ≤ (37 / 64 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (9 / 16 : ℝ) + (1 / 64 : ℝ) * s :=
    ⟨(u - (9 / 16 : ℝ)) * (64 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_32 ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) * Qp ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) * (((9 / 16 : ℝ) + (1 / 64 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2 * (15198262227 / 10000000000 : ℝ) + (1 - (1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2) * (1234301839 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (1173623980965697779 / 5242880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (3917806645844293333 / 2621440000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (3594742121807469141 / 838860800000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (287725405264364615529 / 41943040000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (893796025410259345957 / 134217728000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (2664718530372875684817 / 671088640000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (7482355104787576646349 / 5368709120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (544527692671544717267 / 2147483648000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (5712044922550504403043 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_3 (u : ℝ) (h0 : (37 / 64 : ℝ) ≤ u) (h1 : u ≤ (75 / 128 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (37 / 64 : ℝ) + (1 / 128 : ℝ) * s :=
    ⟨(u - (37 / 64 : ℝ)) * (128 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_13_64 ((1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * Qp ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * (((37 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2 * (15939340407 / 10000000000 : ℝ) + (1 - (1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) * (2270581093 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (5555027018498434412643 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (8019022332517994321069 / 85899345920000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (76226110978969913764053 / 343597383680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (18946809119992934297631 / 68719476736000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (102542413067611579724533 / 549755813888000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (87824715378261177867387 / 1374389534720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (53446371930611253899541 / 5497558138880000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (12197141409821219507213 / 5497558138880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (3257248791827841739611 / 3518437208883200000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_4 (u : ℝ) (h0 : (75 / 128 : ℝ) ≤ u) (h1 : u ≤ (91 / 128 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (75 / 128 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (75 / 128 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_13_64 ((1 - ((75 / 128 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((75 / 128 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((75 / 128 : ℝ) + (1 / 8 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((75 / 128 : ℝ) + (1 / 8 : ℝ) * s)) * (((75 / 128 : ℝ) + (1 / 8 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((75 / 128 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (15939340407 / 10000000000 : ℝ) + (1 - (1 - ((75 / 128 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2270581093 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (3257248791827841739611 / 3518437208883200000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (994022211412553715103859 / 10995116277760000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (126571013526440612207022101 / 21990232555520000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (345061695264603080908317189 / 10995116277760000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (646724278791102282109612277 / 8796093022208000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (202872141456203443162181473 / 2199023255552000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1429133374525058882012202453 / 21990232555520000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (267200265449732897244785363 / 10995116277760000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (330791703131389487416398947 / 87960930222080000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_5 (u : ℝ) (h0 : (91 / 128 : ℝ) ≤ u) (h1 : u ≤ (123 / 128 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (91 / 128 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (91 / 128 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_5_64 ((1 - ((91 / 128 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((91 / 128 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((91 / 128 : ℝ) + (1 / 4 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((91 / 128 : ℝ) + (1 / 4 : ℝ) * s)) * (((91 / 128 : ℝ) + (1 / 4 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((91 / 128 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (12747228911 / 5000000000 : ℝ) + (1 - (1 - ((91 / 128 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (162691691 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (252423469957394703334298723 / 87960930222080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (479870378350387786808829827 / 10995116277760000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (4966707327797765021983526517 / 21990232555520000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1281762887578574893261048849 / 2199023255552000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (7472679067207474840626961973 / 8796093022208000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (7908033356457270144948679701 / 10995116277760000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (7420149794414796379270397429 / 21990232555520000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (808791325164203077656016451 / 10995116277760000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (63484254487995018226109511 / 17592186044416000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_6 (u : ℝ) (h0 : (123 / 128 : ℝ) ≤ u) (h1 : u ≤ (127 / 128 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (123 / 128 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (123 / 128 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_256 ((1 - ((123 / 128 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((123 / 128 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((123 / 128 : ℝ) + (1 / 32 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((123 / 128 : ℝ) + (1 / 32 : ℝ) * s)) * (((123 / 128 : ℝ) + (1 / 32 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((123 / 128 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (44465654471 / 10000000000 : ℝ) + (1 - (1 - ((123 / 128 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (117879701 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (498912069203399362867838307 / 87960930222080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (459873522773376574332950087 / 10995116277760000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (2919579524234660546367683069 / 21990232555520000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (2592977803702139977560965529 / 10995116277760000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (2238492899440512485785497989 / 8796093022208000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1855292584640587305416280449 / 10995116277760000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1442528692330793483328312909 / 21990232555520000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (142762399572499089842370767 / 10995116277760000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (74976555637763237713732547 / 87960930222080000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_7 (u : ℝ) (h0 : (127 / 128 : ℝ) ≤ u) (h1 : u ≤ (255 / 256 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (127 / 128 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (127 / 128 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_1024 ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * (((127 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (58328598087 / 10000000000 : ℝ) + (1 - (1 - ((127 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (29340043 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (94812844024580455212180419 / 87960930222080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (176648764521823894028812867 / 21990232555520000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (2289448960659075592461411669 / 87960930222080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (168308121749156112255383581 / 3518437208883200000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (7665133951368860808788414549 / 140737488355328000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (13813903546225635086461003221 / 351843720888320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (24563327305339888591286057813 / 1407374883553280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (6133424365054813209092274499 / 1407374883553280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (2095847952158509543358147367 / 4503599627370496000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_8 (u : ℝ) (h0 : (255 / 256 : ℝ) ≤ u) (h1 : u ≤ (511 / 512 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (255 / 256 : ℝ) + (1 / 512 : ℝ) * s :=
    ⟨(u - (255 / 256 : ℝ)) * (512 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_2048 ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) * Qp ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) * (((255 / 256 : ℝ) + (1 / 512 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2 * (13052013979 / 2000000000 : ℝ) + (1 - (1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2) * (7329599 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (10645439156149715162457954243 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (19756242135321676298022556867 / 5629499534213120000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (254974588742187530323904576597 / 22517998136852480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (466467340118007683646582417237 / 22517998136852480000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (169091528581633040926761413137 / 7205759403792793600000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1514932698931184216899494296917 / 90071992547409920000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (2675839621357774301540844628053 / 360287970189639680000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (662785617040386961487285289667 / 360287970189639680000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (1120909672016188397481957900227 / 5764607523034234880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_9 (u : ℝ) (h0 : (511 / 512 : ℝ) ≤ u) (h1 : u ≤ (1023 / 1024 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (511 / 512 : ℝ) + (1 / 1024 : ℝ) * s :=
    ⟨(u - (511 / 512 : ℝ)) * (1024 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_4096 ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) * Qp ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) * (((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2 * (72191541703 / 10000000000 : ℝ) + (1 - (1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2) * (1832397 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (1142044435453295755117684703171 / 5764607523034234880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2111773557392777544548128537027 / 1441151880758558720000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (27144144326719071170945523051093 / 5764607523034234880000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (49430361177966559853422588870741 / 5764607523034234880000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (89111725650858796639711358981717 / 9223372036854775808000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (158659116929013526817213176147029 / 23058430092136939520000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (278056768211523513723200364364373 / 92233720368547758080000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (68189254463000132057148121224643 / 92233720368547758080000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (113791420556601742312264147505091 / 1475739525896764129280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_10 (u : ℝ) (h0 : (1023 / 1024 : ℝ) ≤ u) (h1 : u ≤ (2047 / 2048 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s :=
    ⟨(u - (1023 / 1024 : ℝ)) * (2048 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_8192 ((1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) * Qp ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) * (((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) / 2 * (79123013511 / 10000000000 : ℝ) + (1 - (1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) / 2) * (3663451 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (116527179842375482660738368114627 / 1475739525896764129280000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (214605405168769735427802447119299 / 368934881474191032320000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (2745658200917341630956297307833941 / 1475739525896764129280000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (4972616782056799638730053807698517 / 1475739525896764129280000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (8905704049626641663141269095161429 / 2361183241434822606848000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (15728086677562653006754174245554773 / 5902958103587056517120000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (27281002039521595135464323697276501 / 23611832414348226068480000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (6599228161093066497837332986084291 / 23611832414348226068480000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (10802890993764003634634581702422467 / 377789318629571617095680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_11 (u : ℝ) (h0 : (2047 / 2048 : ℝ) ≤ u) (h1 : u ≤ (4095 / 4096 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s :=
    ⟨(u - (2047 / 2048 : ℝ)) * (4096 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_16384 ((1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) * Qp ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) * (((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) / 2 * (86054485319 / 10000000000 : ℝ) + (1 - (1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) / 2) * (1831391 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (11151664848392463784142575708483523 / 377789318629571617095680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (20437305421331944510333735042488259 / 94447329657392904273920000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (259963792646134004378206504447835733 / 377789318629571617095680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (93508463447819161883600419939474961 / 75557863725914323419136000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (830177465759625951966670784093859413 / 604462909807314587353088000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1450267269817169135148197120681641557 / 1511157274518286468382720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (2479812449601950606051794189446831701 / 6044629098073145873530880000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (588155278521633559600424648308066243 / 6044629098073145873530880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (7482182844218097052994362283353407 / 773712524553362671811952640000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_6_12 (u : ℝ) (h0 : (4095 / 4096 : ℝ) ≤ u) (h1 : u ≤ (1 : ℝ)) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (4095 / 4096 : ℝ) + (1 / 4096 : ℝ) * s :=
    ⟨(u - (4095 / 4096 : ℝ)) * (4096 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_131072 ((1 - ((4095 / 4096 : ℝ) + (1 / 4096 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((4095 / 4096 : ℝ) + (1 / 4096 : ℝ) * s)) * Qp ((4095 / 4096 : ℝ) + (1 / 4096 : ℝ) * s) + (1774023 / 1000000000 : ℝ) - ((391897 / 500 : ℝ) * ((1 - ((4095 / 4096 : ℝ) + (1 / 4096 : ℝ) * s)) * (((4095 / 4096 : ℝ) + (1 / 4096 : ℝ) * s) + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * ((1 - ((4095 / 4096 : ℝ) + (1 / 4096 : ℝ) * s)) / 2 * (106848900743 / 10000000000 : ℝ) + (1 - (1 - ((4095 / 4096 : ℝ) + (1 / 4096 : ℝ) * s)) / 2) * (28611 / 1250000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (335538113334485004963927260788191171 / 96714065569170333976494080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (72706570033104817503661541806141 / 2951479051793528258560000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (27095239566711564316568229063 / 360287970189639680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (11276499093450013262803371 / 87960930222080000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (284026305739941196177 / 2147483648000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (6982344326652803301 / 83886080000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (2536835550475896183 / 83886080000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (449971299500111633 / 83886080000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (80541111 / 312500000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pw_6 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (391897 / 500 : ℝ) * ((1 - u) * (u + (4095 / 4194304 : ℝ))) + (33123 / 500 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (1774023 / 1000000000 : ℝ) := by
  rcases le_or_gt u (1 / 2 : ℝ) with h' | h
  · exact pc_6_0 u h0 h'
  rcases le_or_gt u (9 / 16 : ℝ) with h' | h
  · exact pc_6_1 u h.le h'
  rcases le_or_gt u (37 / 64 : ℝ) with h' | h
  · exact pc_6_2 u h.le h'
  rcases le_or_gt u (75 / 128 : ℝ) with h' | h
  · exact pc_6_3 u h.le h'
  rcases le_or_gt u (91 / 128 : ℝ) with h' | h
  · exact pc_6_4 u h.le h'
  rcases le_or_gt u (123 / 128 : ℝ) with h' | h
  · exact pc_6_5 u h.le h'
  rcases le_or_gt u (127 / 128 : ℝ) with h' | h
  · exact pc_6_6 u h.le h'
  rcases le_or_gt u (255 / 256 : ℝ) with h' | h
  · exact pc_6_7 u h.le h'
  rcases le_or_gt u (511 / 512 : ℝ) with h' | h
  · exact pc_6_8 u h.le h'
  rcases le_or_gt u (1023 / 1024 : ℝ) with h' | h
  · exact pc_6_9 u h.le h'
  rcases le_or_gt u (2047 / 2048 : ℝ) with h' | h
  · exact pc_6_10 u h.le h'
  rcases le_or_gt u (4095 / 4096 : ℝ) with h' | h
  · exact pc_6_11 u h.le h'
  exact pc_6_12 u h.le h1

private lemma lb_6 : (20794415409 / 2500000000 : ℝ) ≤ Real.log (2 / (1 / 2048 : ℝ)) := by
  have hl : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  rw [show (2 : ℝ) / (1 / 2048 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith

private theorem band_6 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (hlo : 1 - (1 / 2048 : ℝ) < ρ) (hhi : ρ ≤ 1 - (1 / 16384 : ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ :=
  band_case hbal hbool hW (391897 / 500 : ℝ) (33123 / 500 : ℝ) (1774023 / 1000000000 : ℝ) (4095 / 4194304 : ℝ) (20794415409 / 2500000000 : ℝ) (365038810197600806753115965620215 / 316912650057057350374175801344 : ℝ) (1 / 16384 : ℝ) (1 / 2048 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lb_6 (by unfold Qp; norm_num) (by norm_num) pw_6 hlo hhi


/-! ## Band 7: ε ∈ [1/65536, 1/16384) -/

private lemma pc_7_0 (u : ℝ) (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (1 / 2 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (0 : ℝ) + (1 / 2 : ℝ) * s :=
    ⟨(u - (0 : ℝ)) * (2 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_8 ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) * Qp ((0 : ℝ) + (1 / 2 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) * (((0 : ℝ) + (1 / 2 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2 * (9808295431 / 10000000000 : ℝ) + (1 - (1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) / 2) * (2350021199 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (139533004714451573061 / 655360000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (1716365902846787123979 / 1310720000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (4451874533038221776437 / 1310720000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1259051953293075447579 / 262144000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1045208971273577730729 / 262144000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (2543962349963244607937 / 1310720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (678212956536089146479 / 1310720000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (81633410060158853997 / 1310720000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (15815951715720809 / 10485760000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_1 (u : ℝ) (h0 : (1 / 2 : ℝ) ≤ u) (h1 : u ≤ (9 / 16 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 2 : ℝ) + (1 / 16 : ℝ) * s :=
    ⟨(u - (1 / 2 : ℝ)) * (16 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_15_64 ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) * Qp ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) * (((1 / 2 : ℝ) + (1 / 16 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2 * (14508329359 / 10000000000 : ℝ) + (1 - (1 - ((1 / 2 : ℝ) + (1 / 16 : ℝ) * s)) / 2) * (2136507 / 8000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (4610173796136032581 / 1310720000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (241998348647130052603 / 10485760000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (681576374835439070077 / 10485760000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1071627748091845912087 / 10485760000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (40906445389640684201 / 419430400000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (601307062773781455953 / 10485760000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (209872537642374613943 / 10485760000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (38850615497423857117 / 10485760000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (2792337400289571817 / 10485760000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_2 (u : ℝ) (h0 : (9 / 16 : ℝ) ≤ u) (h1 : u ≤ (37 / 64 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (9 / 16 : ℝ) + (1 / 64 : ℝ) * s :=
    ⟨(u - (9 / 16 : ℝ)) * (64 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_7_32 ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) * Qp ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) * (((9 / 16 : ℝ) + (1 / 64 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2 * (15198262227 / 10000000000 : ℝ) + (1 - (1 - ((9 / 16 : ℝ) + (1 / 64 : ℝ) * s)) / 2) * (1234301839 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (3211959884247348201 / 10485760000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (87962712068544394891 / 41943040000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (10401015861449466879 / 1677721600000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (422184275490788637 / 40960000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1409751129348977216629 / 134217728000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (4485023015671371470049 / 671088640000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (13814006680956056997453 / 5368709120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (1162422843293599295699 / 2147483648000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (16011498446019018166371 / 343597383680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_3 (u : ℝ) (h0 : (37 / 64 : ℝ) ≤ u) (h1 : u ≤ (75 / 128 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (37 / 64 : ℝ) + (1 / 128 : ℝ) * s :=
    ⟨(u - (37 / 64 : ℝ)) * (128 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_13_64 ((1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * Qp ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) * (((37 / 64 : ℝ) + (1 / 128 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2 * (15939340407 / 10000000000 : ℝ) + (1 - (1 - ((37 / 64 : ℝ) + (1 / 128 : ℝ) * s)) / 2) * (2270581093 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (15874293250054549737571 / 343597383680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (26335704918173961093293 / 85899345920000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (300545726602565754288341 / 343597383680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (95985862222716192792607 / 68719476736000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (747612843462893387526901 / 549755813888000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1130461036575323239177339 / 1374389534720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1649981258478532267929877 / 5497558138880000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (330502413993397763918861 / 5497558138880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (17837210960465894239067 / 3518437208883200000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_4 (u : ℝ) (h0 : (75 / 128 : ℝ) ≤ u) (h1 : u ≤ (151 / 256 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (75 / 128 : ℝ) + (1 / 256 : ℝ) * s :=
    ⟨(u - (75 / 128 : ℝ)) * (256 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_13_64 ((1 - ((75 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((75 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * Qp ((75 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((75 / 128 : ℝ) + (1 / 256 : ℝ) * s)) * (((75 / 128 : ℝ) + (1 / 256 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((75 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2 * (15939340407 / 10000000000 : ℝ) + (1 - (1 - ((75 / 128 : ℝ) + (1 / 256 : ℝ) * s)) / 2) * (2270581093 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (17837210960465894239067 / 3518437208883200000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (676785994048146540092303 / 21990232555520000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (6931329521202500329065709 / 87960930222080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (9706546311321571250318977 / 87960930222080000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (12956313222124864905716197 / 140737488355328000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (3339173209857754082520901 / 70368744177664000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (22323537229463019420131357 / 1407374883553280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (5312089622090109311499719 / 1407374883553280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (12668355925338838532988547 / 22517998136852480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_5 (u : ℝ) (h0 : (151 / 256 : ℝ) ≤ u) (h1 : u ≤ (183 / 256 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (151 / 256 : ℝ) + (1 / 8 : ℝ) * s :=
    ⟨(u - (151 / 256 : ℝ)) * (8 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_13_64 ((1 - ((151 / 256 : ℝ) + (1 / 8 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((151 / 256 : ℝ) + (1 / 8 : ℝ) * s)) * Qp ((151 / 256 : ℝ) + (1 / 8 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((151 / 256 : ℝ) + (1 / 8 : ℝ) * s)) * (((151 / 256 : ℝ) + (1 / 8 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((151 / 256 : ℝ) + (1 / 8 : ℝ) * s)) / 2 * (15939340407 / 10000000000 : ℝ) + (1 - (1 - ((151 / 256 : ℝ) + (1 / 8 : ℝ) * s)) / 2) * (2270581093 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (12668355925338838532988547 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (15616401944482935130528007 / 562949953421312000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (30940219764778141559406040661 / 5629499534213120000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (87542114968692248359243601077 / 2814749767106560000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (166272567759165775129081161493 / 2251799813685248000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (262665274176754905868918721909 / 2814749767106560000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (14873168432201280663150251293 / 225179981368524800000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (69772348808746433608370548963 / 2814749767106560000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (86646479404908777415490200451 / 22517998136852480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_6 (u : ℝ) (h0 : (183 / 256 : ℝ) ≤ u) (h1 : u ≤ (247 / 256 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (183 / 256 : ℝ) + (1 / 4 : ℝ) * s :=
    ⟨(u - (183 / 256 : ℝ)) * (4 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_5_64 ((1 - ((183 / 256 : ℝ) + (1 / 4 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((183 / 256 : ℝ) + (1 / 4 : ℝ) * s)) * Qp ((183 / 256 : ℝ) + (1 / 4 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((183 / 256 : ℝ) + (1 / 4 : ℝ) * s)) * (((183 / 256 : ℝ) + (1 / 4 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((183 / 256 : ℝ) + (1 / 4 : ℝ) * s)) / 2 * (12747228911 / 5000000000 : ℝ) + (1 - (1 - ((183 / 256 : ℝ) + (1 / 4 : ℝ) * s)) / 2) * (162691691 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (71919295886529303103756362627 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (25619276366038601849349875751 / 562949953421312000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1296081007684770559608196764181 / 5629499534213120000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1654681188538183446369147877077 / 2814749767106560000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1917283529232602397010098989973 / 2251799813685248000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (2018981149198440915531050102869 / 2814749767106560000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (376672629139283659586400243153 / 1125899906842624000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (202910205438759581744707475523 / 2814749767106560000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (74817105930853799767700491651 / 22517998136852480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_7 (u : ℝ) (h0 : (247 / 256 : ℝ) ≤ u) (h1 : u ≤ (255 / 256 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (247 / 256 : ℝ) + (1 / 32 : ℝ) * s :=
    ⟨(u - (247 / 256 : ℝ)) * (32 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_256 ((1 - ((247 / 256 : ℝ) + (1 / 32 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((247 / 256 : ℝ) + (1 / 32 : ℝ) * s)) * Qp ((247 / 256 : ℝ) + (1 / 32 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((247 / 256 : ℝ) + (1 / 32 : ℝ) * s)) * (((247 / 256 : ℝ) + (1 / 32 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((247 / 256 : ℝ) + (1 / 32 : ℝ) * s)) / 2 * (44465654471 / 10000000000 : ℝ) + (1 - (1 - ((247 / 256 : ℝ) + (1 / 32 : ℝ) * s)) / 2) * (117879701 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (120423122565793523208741277059 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (109418443938760568246126335019 / 2814749767106560000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (682120419855058304732704750853 / 5629499534213120000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (591328204411743657865650156573 / 2814749767106560000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (493340908877461768496720562293 / 2251799813685248000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (387942940157720285000915968013 / 2814749767106560000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (274914583990439612753236373733 / 5629499534213120000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (22004560399822890589811682779 / 2814749767106560000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (3580964541792015500321740739 / 22517998136852480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_8 (u : ℝ) (h0 : (255 / 256 : ℝ) ≤ u) (h1 : u ≤ (511 / 512 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (255 / 256 : ℝ) + (1 / 512 : ℝ) * s :=
    ⟨(u - (255 / 256 : ℝ)) * (512 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_2048 ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) * Qp ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) * (((255 / 256 : ℝ) + (1 / 512 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2 * (13052013979 / 2000000000 : ℝ) + (1 - (1 - ((255 / 256 : ℝ) + (1 / 512 : ℝ) * s)) / 2) * (7329599 / 5000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (11715427236977499689992312771 / 22517998136852480000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (21792945397405599387978568899 / 5629499534213120000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (282044219276134654871710874709 / 22517998136852480000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (517721381832996824919039272789 / 22517998136852480000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (188440341893486850146481859089 / 7205759403792793600000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1696905641978505794604075793749 / 90071992547409920000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (3016780814650388344764761696341 / 360287970189639680000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (753631956420669489441191330499 / 360287970189639680000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (1289486168993198437055343738819 / 5764607523034234880000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_9 (u : ℝ) (h0 : (511 / 512 : ℝ) ≤ u) (h1 : u ≤ (1023 / 1024 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (511 / 512 : ℝ) + (1 / 1024 : ℝ) * s :=
    ⟨(u - (511 / 512 : ℝ)) * (1024 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_4096 ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) * Qp ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) * (((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2 * (72191541703 / 10000000000 : ℝ) + (1 - (1 - ((511 / 512 : ℝ) + (1 / 1024 : ℝ) * s)) / 2) * (1832397 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (1307954122546376494771421953987 / 5764607523034234880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2426395261227985229203797588419 / 1441151880758558720000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (31308183544860241298199613467221 / 5764607523034234880000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (57277315841868656526480217096277 / 5764607523034234880000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (103843798431348965491725510219349 / 9223372036854775808000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (186200411390258740870639268195413 / 23058430092136939520000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (329295298924329545204048127607381 / 92233720368547758080000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (81731002032402270780017647621571 / 92233720368547758080000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (138680189849627336743372102668227 / 1475739525896764129280000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_10 (u : ℝ) (h0 : (1023 / 1024 : ℝ) ≤ u) (h1 : u ≤ (2047 / 2048 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s :=
    ⟨(u - (1023 / 1024 : ℝ)) * (2048 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_8192 ((1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) * Qp ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) * (((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) / 2 * (79123013511 / 10000000000 : ℝ) + (1 - (1 - ((1023 / 1024 : ℝ) + (1 / 2048 : ℝ) * s)) / 2) * (3663451 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (141070747736527444033655700295619 / 1475739525896764129280000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (260975660401867762299935837553603 / 368934881474191032320000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (3356812022366974867635146938926677 / 1475739525896764129280000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (6118878073246874638427317399908949 / 1475739525896764129280000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (11046160232424982326018124939632213 / 2361183241434822606848000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (19704918851668862881078943254596181 / 5902958103587056517120000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (34626611220099366424468776355558997 / 23611832414348226068480000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (8524273654890042861429380785650627 / 23611832414348226068480000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (14305642131676779462836114238812099 / 377789318629571617095680000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_11 (u : ℝ) (h0 : (2047 / 2048 : ℝ) ≤ u) (h1 : u ≤ (4095 / 4096 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s :=
    ⟨(u - (2047 / 2048 : ℝ)) * (4096 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_16384 ((1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) * Qp ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) * (((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) / 2 * (86054485319 / 10000000000 : ℝ) + (1 - (1 - ((2047 / 2048 : ℝ) + (1 / 4096 : ℝ) * s)) / 2) * (1831391 / 10000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (14610407281616061422117719906004931 / 377789318629571617095680000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (26940632310788101251164664569206723 / 94447329657392904273920000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (345212578282030837031019693665353301 / 377789318629571617095680000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (125289029720136221366338245963865617 / 75557863725914323419136000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1124795332107920522101579347711602261 / 604462909807314587353088000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1993130776655087648215884454664799829 / 1511157274518286468382720000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (3472801745342609222148528470908493397 / 6044629098073145873530880000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (845371938975245859721485532581496771 / 6044629098073145873530880000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (11173767124066281414668927350564159 / 773712524553362671811952640000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_12 (u : ℝ) (h0 : (4095 / 4096 : ℝ) ≤ u) (h1 : u ≤ (8191 / 8192 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (4095 / 4096 : ℝ) + (1 / 8192 : ℝ) * s :=
    ⟨(u - (4095 / 4096 : ℝ)) * (8192 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_32768 ((1 - ((4095 / 4096 : ℝ) + (1 / 8192 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((4095 / 4096 : ℝ) + (1 / 8192 : ℝ) * s)) * Qp ((4095 / 4096 : ℝ) + (1 / 8192 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((4095 / 4096 : ℝ) + (1 / 8192 : ℝ) * s)) * (((4095 / 4096 : ℝ) + (1 / 8192 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((4095 / 4096 : ℝ) + (1 / 8192 : ℝ) * s)) / 2 * (92985957127 / 10000000000 : ℝ) + (1 - (1 - ((4095 / 4096 : ℝ) + (1 / 8192 : ℝ) * s)) / 2) * (228903 / 2500000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (1435652927148704749416925299217035203 / 96714065569170333976494080000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2636503573905248530328129007377989571 / 24178516392292583494123520000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (33621657032804774919741534231602425429 / 96714065569170333976494080000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (60660205436583518547822370602921696853 / 96714065569170333976494080000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (108145547419405062203301179328372788821 / 154742504910672534362390528000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (189924073649462550020592665664900070997 / 386856262276681335905976320000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (327079512575498151983155470949204831829 / 1547425049106725343623905280000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (78364651921707966659008363060044963779 / 1547425049106725343623905280000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (126536257696414731597353521789647908803 / 24758800785707605497982484480000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_13 (u : ℝ) (h0 : (8191 / 8192 : ℝ) ≤ u) (h1 : u ≤ (16383 / 16384 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (8191 / 8192 : ℝ) + (1 / 16384 : ℝ) * s :=
    ⟨(u - (8191 / 8192 : ℝ)) * (16384 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_3_65536 ((1 - ((8191 / 8192 : ℝ) + (1 / 16384 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((8191 / 8192 : ℝ) + (1 / 16384 : ℝ) * s)) * Qp ((8191 / 8192 : ℝ) + (1 / 16384 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((8191 / 8192 : ℝ) + (1 / 16384 : ℝ) * s)) * (((8191 / 8192 : ℝ) + (1 / 16384 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((8191 / 8192 : ℝ) + (1 / 16384 : ℝ) * s)) / 2 * (19983485787 / 2000000000 : ℝ) + (1 - (1 - ((8191 / 8192 : ℝ) + (1 / 16384 : ℝ) * s)) / 2) * (91557 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (26302921360892162220212615190417597223 / 4951760157141521099596496896000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (48083183442928897335494543800773935911 / 1237940039285380274899124224000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (609819658370843115760266475218596623889 / 4951760157141521099596496896000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (1092894134203681591739213168725335430673 / 4951760157141521099596496896000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (1932187171525147196247593092987574367761 / 7922816251426433759354395033600000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (3356950673571319366272098134585574888977 / 19807040628566084398385987584000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (5698611032550456860467784238280621225489 / 79228162514264337593543950336000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (1337965062319431707308301807624686355239 / 79228162514264337593543950336000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (2095257931221932785030003745938478883623 / 1267650600228229401496703205376000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pc_7_14 (u : ℝ) (h0 : (16383 / 16384 : ℝ) ≤ u) (h1 : u ≤ (1 : ℝ)) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (16383 / 16384 : ℝ) + (1 / 16384 : ℝ) * s :=
    ⟨(u - (16383 / 16384 : ℝ)) * (16384 : ℝ), by ring⟩
  have hs0 : 0 ≤ s := by linarith only [h0]
  have hs1 : 0 ≤ 1 - s := by linarith only [h1]
  have ht := tan_1_131072 ((1 - ((16383 / 16384 : ℝ) + (1 / 16384 : ℝ) * s)) / 2) (by linarith only [h1]) (by linarith only [h0])
  have hkey : 0 ≤ (1 - ((16383 / 16384 : ℝ) + (1 / 16384 : ℝ) * s)) * Qp ((16383 / 16384 : ℝ) + (1 / 16384 : ℝ) * s) + (316349 / 500000000 : ℝ) - ((200621 / 250 : ℝ) * ((1 - ((16383 / 16384 : ℝ) + (1 / 16384 : ℝ) * s)) * (((16383 / 16384 : ℝ) + (1 / 16384 : ℝ) * s) + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * ((1 - ((16383 / 16384 : ℝ) + (1 / 16384 : ℝ) * s)) / 2 * (1841172199 / 156250000 : ℝ) + (1 - (1 - ((16383 / 16384 : ℝ) + (1 / 16384 : ℝ) * s)) / 2) * (15259 / 2000000000 : ℝ))) :=
    le_of_le_of_eq (by positivity : (0 : ℝ) ≤ (4410542763200251658296941091337950982083 / 6338253001141147007483516026880000000000000 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (245057395044193037780415758114558013 / 48357032784585166988247040000000000000 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (23588189130938990309914220217543 / 1475739525896764129280000000000000 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (512528616962126148790602223 / 18014398509481984000000000000 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (17126931159644482345233 / 549755813888000000000000 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (229605635633171352489 / 10737418240000000000000 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (95741431870828671203 / 10737418240000000000000 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (21891425304663333189 / 10737418240000000000000 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (382098267 / 2000000000000 : ℝ) * s ^ 8 * (1 - s) ^ 0)
      (by unfold Qp; ring)
  exact piece_close hkey (mul_le_mul_of_nonneg_left ht (by norm_num))

private lemma pw_7 (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (200621 / 250 : ℝ) * ((1 - u) * (u + (32767 / 268435456 : ℝ))) + (57887 / 1000 : ℝ) * Real.binEntropy ((1 - u) / 2) ≤ (1 - u) * Qp u + (316349 / 500000000 : ℝ) := by
  rcases le_or_gt u (1 / 2 : ℝ) with h' | h
  · exact pc_7_0 u h0 h'
  rcases le_or_gt u (9 / 16 : ℝ) with h' | h
  · exact pc_7_1 u h.le h'
  rcases le_or_gt u (37 / 64 : ℝ) with h' | h
  · exact pc_7_2 u h.le h'
  rcases le_or_gt u (75 / 128 : ℝ) with h' | h
  · exact pc_7_3 u h.le h'
  rcases le_or_gt u (151 / 256 : ℝ) with h' | h
  · exact pc_7_4 u h.le h'
  rcases le_or_gt u (183 / 256 : ℝ) with h' | h
  · exact pc_7_5 u h.le h'
  rcases le_or_gt u (247 / 256 : ℝ) with h' | h
  · exact pc_7_6 u h.le h'
  rcases le_or_gt u (255 / 256 : ℝ) with h' | h
  · exact pc_7_7 u h.le h'
  rcases le_or_gt u (511 / 512 : ℝ) with h' | h
  · exact pc_7_8 u h.le h'
  rcases le_or_gt u (1023 / 1024 : ℝ) with h' | h
  · exact pc_7_9 u h.le h'
  rcases le_or_gt u (2047 / 2048 : ℝ) with h' | h
  · exact pc_7_10 u h.le h'
  rcases le_or_gt u (4095 / 4096 : ℝ) with h' | h
  · exact pc_7_11 u h.le h'
  rcases le_or_gt u (8191 / 8192 : ℝ) with h' | h
  · exact pc_7_12 u h.le h'
  rcases le_or_gt u (16383 / 16384 : ℝ) with h' | h
  · exact pc_7_13 u h.le h'
  exact pc_7_14 u h.le h1

private lemma lb_7 : (20794415409 / 2000000000 : ℝ) ≤ Real.log (2 / (1 / 16384 : ℝ)) := by
  have hl : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  rw [show (2 : ℝ) / (1 / 16384 : ℝ) = 2 ^ 15 by norm_num, Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith

private theorem band_7 {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (hlo : 1 - (1 / 16384 : ℝ) < ρ) (hhi : ρ ≤ 1 - (1 / 65536 : ℝ)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ :=
  band_case hbal hbool hW (200621 / 250 : ℝ) (57887 / 1000 : ℝ) (316349 / 500000000 : ℝ) (32767 / 268435456 : ℝ) (20794415409 / 2000000000 : ℝ) (5981343442595243977805112202574168055 / 5192296858534827628530496329220096 : ℝ) (1 / 65536 : ℝ) (1 / 16384 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lb_7 (by unfold Qp; norm_num) (by norm_num) pw_7 hlo hhi

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 17 / 20 →
      (∀ i : Fin N, fc g {i} < 9 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 65535 / 65536 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool hmono hndict hW hWc hsmall hex hlo hhi
  rcases le_or_gt ρ (99 / 100) with h0 | h0
  · exact SymQStab.Nine.exteriorHighMidCoeffLowBand N g ρ hbal hbool hmono hndict hW hWc
      hsmall hex hlo h0
  rcases le_or_gt ρ (1 - (1 / 128 : ℝ)) with hb1 | hn1
  · exact band_1 hbal hbool hWc (by linarith) hb1
  rcases le_or_gt ρ (1 - (3 / 512 : ℝ)) with hb2 | hn2
  · exact band_2 hbal hbool hWc (by linarith) hb2
  rcases le_or_gt ρ (1 - (1 / 256 : ℝ)) with hb3 | hn3
  · exact band_3 hbal hbool hWc (by linarith) hb3
  rcases le_or_gt ρ (1 - (1 / 512 : ℝ)) with hb4 | hn4
  · exact band_4 hbal hbool hWc (by linarith) hb4
  rcases le_or_gt ρ (1 - (1 / 2048 : ℝ)) with hb5 | hn5
  · exact band_5 hbal hbool hWc (by linarith) hb5
  rcases le_or_gt ρ (1 - (1 / 16384 : ℝ)) with hb6 | hn6
  · exact band_6 hbal hbool hWc (by linarith) hb6
  exact band_7 hbal hbool hWc (by linarith) (by linarith)
