-- Prove2me | solution 1 for SymQStab.Half.regime1SmallW1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:26:17.288608+00:00
-- url     : https://prove2.me/submissions/dc5da638-a3ad-4bf9-952f-41d3759ec0dd

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBounded noiseKernel noiseOp D deficit)
open SymQStab.Structure (chi fc W1)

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

private lemma noiseOp_comp {N : ℕ} (r₁ r₂ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp r₁ (noiseOp r₂ f) x = noiseOp (r₁ * r₂) f x := by
  have h1 : ∀ y, noiseOp r₂ f y = ∑ S : Finset (Fin N), r₂ ^ S.card * fc f S * chi S y :=
    noiseOp_walsh r₂ f
  change ∑ y, noiseKernel r₁ x y * noiseOp r₂ f y = noiseOp (r₁ * r₂) f x
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ S : Finset (Fin N), ∑ y : Fin N → Bool,
      noiseKernel r₁ x y * (r₂ ^ S.card * fc f S * chi S y) =
      ∑ S : Finset (Fin N), (r₁ * r₂) ^ S.card * fc f S * chi S x := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : (∑ y, noiseKernel r₁ x y * (r₂ ^ S.card * fc f S * chi S y)) =
        r₂ ^ S.card * fc f S * noiseOp r₁ (chi S) x := by
      unfold noiseOp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hS, noiseOp_chi, mul_pow]
    ring
  rw [h2, ← noiseOp_walsh]

private lemma expect_sq_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => (noiseOp ρ f x) ^ 2) =
      ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 := by
  have hpow : ∀ x, (noiseOp ρ f x) ^ 2 =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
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

private def consEquiv (N : ℕ) : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := Fin.cons_self_tail x

private lemma expect_succ {N : ℕ} (F : (Fin (N + 1) → Bool) → ℝ) :
    expect F = (expect (fun x' => F (Fin.cons true x')) + expect (fun x' => F (Fin.cons false x'))) / 2 := by
  unfold expect
  have hsum : ∑ x : Fin (N + 1) → Bool, F x =
      ∑ x' : Fin N → Bool, (F (Fin.cons true x') + F (Fin.cons false x')) := by
    rw [← Equiv.sum_comp (consEquiv N)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Fintype.sum_bool]
    rfl
  rw [hsum, Finset.sum_add_distrib, pow_succ]
  ring

private lemma noiseOp_cons {N : ℕ} (r : ℝ) (v : (Fin (N + 1) → Bool) → ℝ) (b : Bool) (x' : Fin N → Bool) :
    let v₀ : (Fin N → Bool) → ℝ := fun y' => (v (Fin.cons true y') + v (Fin.cons false y')) / 2
    let v₁ : (Fin N → Bool) → ℝ := fun y' => (v (Fin.cons true y') - v (Fin.cons false y')) / 2
    noiseOp r v (Fin.cons b x') = noiseOp r v₀ x' + (if b then r else -r) * noiseOp r v₁ x' := by
  intro v₀ v₁
  unfold noiseOp
  have hsum : ∑ y : Fin (N + 1) → Bool, noiseKernel r (Fin.cons b x') y * v y =
      ∑ y' : Fin N → Bool,
        (noiseKernel r (Fin.cons b x') (Fin.cons true y') * v (Fin.cons true y') +
         noiseKernel r (Fin.cons b x') (Fin.cons false y') * v (Fin.cons false y')) := by
    rw [← Equiv.sum_comp (consEquiv N)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Fintype.sum_bool]
    rfl
  have hker : ∀ (b' : Bool) (y' : Fin N → Bool),
      noiseKernel r (Fin.cons b x') (Fin.cons b' y') =
        (if b = b' then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' := by
    intro b' y'
    unfold noiseKernel
    rw [Fin.prod_univ_succ]
    simp
  rw [hsum]
  simp_rw [hker]
  have hterm : ∀ y' : Fin N → Bool,
      ((if b = true then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' * v (Fin.cons true y') +
       (if b = false then (1 + r) / 2 else (1 - r) / 2) * noiseKernel r x' y' * v (Fin.cons false y')) =
      noiseKernel r x' y' * v₀ y' + (if b then r else -r) * (noiseKernel r x' y' * v₁ y') := by
    intro y'
    dsimp [v₀, v₁]
    cases b <;> simp <;> ring
  rw [Finset.sum_congr rfl (fun y' _ => hterm y'), Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma expect_sq_cs {N : ℕ} (A B : (Fin N → Bool) → ℝ) :
    (expect (fun x => A x ^ 2 * B x ^ 2)) ^ 2 ≤
      expect (fun x => A x ^ 4) * expect (fun x => B x ^ 4) := by
  unfold expect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → Bool))
    (fun x => A x ^ 2) (fun x => B x ^ 2)
  have hA4 : ∑ x : Fin N → Bool, (A x ^ 2) ^ 2 = ∑ x : Fin N → Bool, A x ^ 4 :=
    Finset.sum_congr rfl fun x _ => by ring
  have hB4 : ∑ x : Fin N → Bool, (B x ^ 2) ^ 2 = ∑ x : Fin N → Bool, B x ^ 4 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [hA4, hB4] at hcs
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (by positivity)

private lemma bonami_two_four :
    ∀ (N : ℕ) (r : ℝ), r ^ 2 ≤ 1 / 3 →
      ∀ (u : (Fin N → Bool) → ℝ),
        expect (fun x => (noiseOp r u x) ^ 4) ≤ (expect (fun x => u x ^ 2)) ^ 2 := by
  intro N
  induction N with
  | zero =>
    intro r _ u
    unfold expect noiseOp noiseKernel
    simp [Finset.univ_unique, Fin.default_eq_zero]; exact le_of_eq (by ring)
  | succ N ih =>
    intro r hr u
    let u₀ : (Fin N → Bool) → ℝ := fun y' => (u (Fin.cons true y') + u (Fin.cons false y')) / 2
    let u₁ : (Fin N → Bool) → ℝ := fun y' => (u (Fin.cons true y') - u (Fin.cons false y')) / 2
    let A : (Fin N → Bool) → ℝ := noiseOp r u₀
    let B : (Fin N → Bool) → ℝ := noiseOp r u₁
    have hL : expect (fun x => (noiseOp r u x) ^ 4) =
        expect (fun x' => A x' ^ 4) + 6 * r ^ 2 * expect (fun x' => A x' ^ 2 * B x' ^ 2) +
          r ^ 4 * expect (fun x' => B x' ^ 4) := by
      rw [expect_succ]
      simp_rw [noiseOp_cons r u]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hA_eq : ∀ x', noiseOp r u₀ x' = A x' := fun _ => rfl
      have hB_eq : ∀ x', noiseOp r u₁ x' = B x' := fun _ => rfl
      have hid : ∀ x', (A x' + r * B x') ^ 4 + (A x' + -r * B x') ^ 4 =
          2 * (A x' ^ 4 + 6 * r ^ 2 * (A x' ^ 2 * B x' ^ 2) + r ^ 4 * B x' ^ 4) := by
        intro x'; ring
      unfold expect at *
      rw [← add_div, ← Finset.sum_add_distrib]
      have hsum_eq : (∑ x', ((noiseOp r (fun y' => (u (Fin.cons true y') + u (Fin.cons false y')) / 2) x' +
          r * noiseOp r (fun y' => (u (Fin.cons true y') - u (Fin.cons false y')) / 2) x') ^ 4 +
          (noiseOp r (fun y' => (u (Fin.cons true y') + u (Fin.cons false y')) / 2) x' +
          -r * noiseOp r (fun y' => (u (Fin.cons true y') - u (Fin.cons false y')) / 2) x') ^ 4)) =
          ∑ x', 2 * (A x' ^ 4 + 6 * r ^ 2 * (A x' ^ 2 * B x' ^ 2) + r ^ 4 * B x' ^ 4) :=
        Finset.sum_congr rfl fun x' _ => hid x'
      rw [hsum_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hR : expect (fun x => u x ^ 2) =
        expect (fun x' => u₀ x' ^ 2) + expect (fun x' => u₁ x' ^ 2) := by
      rw [expect_succ]
      have hid : ∀ x', u (Fin.cons true x') ^ 2 + u (Fin.cons false x') ^ 2 =
          2 * (u₀ x' ^ 2 + u₁ x' ^ 2) := by
        intro x'; dsimp [u₀, u₁]; ring
      unfold expect
      rw [← add_div, ← Finset.sum_add_distrib]
      simp_rw [hid, ← Finset.mul_sum, Finset.sum_add_distrib]
      ring
    have hcs := expect_sq_cs A B
    have hih0 : expect (fun x' => A x' ^ 4) ≤ (expect (fun x' => u₀ x' ^ 2)) ^ 2 := ih r hr u₀
    have hih1 : expect (fun x' => B x' ^ 4) ≤ (expect (fun x' => u₁ x' ^ 2)) ^ 2 := ih r hr u₁
    have hAB_nonneg : 0 ≤ expect (fun x' => A x' ^ 2 * B x' ^ 2) := by
      unfold expect
      exact div_nonneg (Finset.sum_nonneg fun x' _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    have hE0_nonneg : 0 ≤ expect (fun x' => u₀ x' ^ 2) := by
      unfold expect; exact div_nonneg (Finset.sum_nonneg fun x' _ => sq_nonneg _) (by positivity)
    have hE1_nonneg : 0 ≤ expect (fun x' => u₁ x' ^ 2) := by
      unfold expect; exact div_nonneg (Finset.sum_nonneg fun x' _ => sq_nonneg _) (by positivity)
    have hAB_le : expect (fun x' => A x' ^ 2 * B x' ^ 2) ≤
        expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2) := by
      have hsq : (expect (fun x' => A x' ^ 2 * B x' ^ 2)) ^ 2 ≤
          (expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2)) ^ 2 := by
        calc (expect (fun x' => A x' ^ 2 * B x' ^ 2)) ^ 2
            ≤ expect (fun x' => A x' ^ 4) * expect (fun x' => B x' ^ 4) := hcs
          _ ≤ (expect (fun x' => u₀ x' ^ 2)) ^ 2 * (expect (fun x' => u₁ x' ^ 2)) ^ 2 :=
              mul_le_mul hih0 hih1
                (by unfold expect; exact div_nonneg (Finset.sum_nonneg fun x' _ => by positivity) (by positivity))
                (sq_nonneg _)
          _ = (expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2)) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (mul_nonneg hE0_nonneg hE1_nonneg)
    have hr6 : 6 * r ^ 2 ≤ 2 := by linarith
    have hr4 : r ^ 4 ≤ 1 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg r]
    have hB4_nonneg : 0 ≤ expect (fun x' => B x' ^ 4) := by
      unfold expect; exact div_nonneg (Finset.sum_nonneg fun x' _ => by positivity) (by positivity)
    rw [hL, hR]
    calc expect (fun x' => A x' ^ 4) + 6 * r ^ 2 * expect (fun x' => A x' ^ 2 * B x' ^ 2) +
          r ^ 4 * expect (fun x' => B x' ^ 4)
        ≤ (expect (fun x' => u₀ x' ^ 2)) ^ 2 + 2 * (expect (fun x' => u₀ x' ^ 2) * expect (fun x' => u₁ x' ^ 2)) +
          1 * (expect (fun x' => u₁ x' ^ 2)) ^ 2 := by
            have h1 := mul_le_mul hr6 hAB_le hAB_nonneg (by norm_num)
            have h2 := mul_le_mul hr4 hih1 hB4_nonneg (by norm_num)
            linarith
      _ = (expect (fun x' => u₀ x' ^ 2) + expect (fun x' => u₁ x' ^ 2)) ^ 2 := by ring


private lemma parseval_bounded {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbdd : IsBounded f) :
    ∑ S : Finset (Fin N), fc f S ^ 2 ≤ 1 := by
  have h := expect_sq_noiseOp 1 f
  have hop1 : ∀ x, noiseOp 1 f x = f x := by
    intro x
    rw [noiseOp_walsh]
    simp only [one_pow, one_mul]
    exact (walsh_expansion f x).symm
  have hfsq : ∀ x, f x ^ 2 ≤ 1 := fun x => by
    have := abs_le.mp (hbdd x)
    nlinarith
  simp only [hop1, one_pow, one_mul] at h
  rw [← h]
  unfold expect
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  calc (∑ x : Fin N → Bool, f x ^ 2) / (2 : ℝ) ^ N
      ≤ (∑ _x : Fin N → Bool, (1 : ℝ)) / (2 : ℝ) ^ N :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hfsq x) h2N.le
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; rw [div_self h2N.ne']

private lemma abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} {g : (Fin N → Bool) → ℝ}
    (hρ : |ρ| ≤ 1) (hg : IsBounded g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hg y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma expect_sq_noiseOp_le_deg {N : ℕ} {g : (Fin N → Bool) → ℝ} {r : ℝ}
    (hbal : IsBalanced g) (hbdd : IsBounded g) (hr1 : r ^ 2 ≤ 1) :
    expect (fun x => (noiseOp r g x) ^ 2) ≤ r ^ 2 * W1 g + r ^ 4 * (1 - W1 g) := by
  rw [expect_sq_noiseOp]
  have hfc0 : fc g ∅ = 0 := by
    unfold fc expect chi IsBalanced at *
    simp [hbal]
  have hW1_eq : W1 g = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), fc g S ^ 2 := by
    unfold W1
    refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i _ j _ h; simpa using h
    · intro S hS
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
      exact ⟨i, Finset.mem_univ i, hi.symm⟩
    · intro i _; rfl
  have hsplit : ∑ S : Finset (Fin N), r ^ (2 * S.card) * fc g S ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), r ^ (2 * S.card) * fc g S ^ 2 +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), r ^ (2 * S.card) * fc g S ^ 2 := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = 1), r ^ (2 * S.card) * fc g S ^ 2 =
      r ^ 2 * W1 g := by
    rw [hW1_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_filter.mp hS).2, mul_one]
  have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), r ^ (2 * S.card) * fc g S ^ 2 ≤
      r ^ 4 * (1 - W1 g) := by
    have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1),
        r ^ (2 * S.card) * fc g S ^ 2 ≤ r ^ 4 * fc g S ^ 2 := by
      intro S hS
      by_cases hS0 : S = ∅
      · subst hS0; simp [hfc0]
      · have hcard : 2 ≤ S.card := by
          have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          have hne := (Finset.mem_filter.mp hS).2
          omega
        have hpow : r ^ (2 * S.card) ≤ r ^ 4 := by
          have hsq : (r ^ 2) ^ S.card ≤ (r ^ 2) ^ 2 :=
            pow_le_pow_of_le_one (sq_nonneg r) hr1 hcard
          have hl : r ^ (2 * S.card) = (r ^ 2) ^ S.card := by rw [← pow_mul]
          have hr' : r ^ 4 = (r ^ 2) ^ 2 := by ring
          rw [hl, hr']; exact hsq
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hsum_rest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc g S ^ 2 ≤ 1 - W1 g := by
      have hp := parseval_bounded hbdd
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin N) => S.card = 1),
          ← hW1_eq] at hp
      linarith
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), r ^ (2 * S.card) * fc g S ^ 2
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), r ^ 4 * fc g S ^ 2 :=
          Finset.sum_le_sum hterm
      _ = r ^ 4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ¬ S.card = 1), fc g S ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ r ^ 4 * (1 - W1 g) := mul_le_mul_of_nonneg_left hsum_rest (by positivity)
  rw [hsplit, h1]
  linarith

private lemma D_lower_bound {t : ℝ} (ht : |t| ≤ 1) :
    Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 - 1 / 4 * t ^ 4 ≤ D t := by
  unfold D
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  let s := Real.sqrt (1 - t ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg t]
  have ht2_eq : t ^ 2 = 1 - s ^ 2 := by linarith
  have hsqrt2_ge : (7 : ℝ) / 5 ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcross_nonneg : 0 ≤ (1 - t ^ 2 / 8) * t ^ 4 := by
    have : 0 ≤ 1 - t ^ 2 / 8 := by linarith
    positivity
  have hsq_le : (Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 - 1 / 4 * t ^ 4) ^ 2 ≤ 1 + s := by
    have h1 : (Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 - 1 / 4 * t ^ 4) ^ 2 =
        Real.sqrt 2 ^ 2 * (1 - t ^ 2 / 8) ^ 2 -
          Real.sqrt 2 / 2 * ((1 - t ^ 2 / 8) * t ^ 4) + t ^ 8 / 16 := by ring
    have h2 : (7 : ℝ) / 5 / 2 * ((1 - t ^ 2 / 8) * t ^ 4) ≤
        Real.sqrt 2 / 2 * ((1 - t ^ 2 / 8) * t ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) hcross_nonneg
    have hpoly : 2 * (1 - t ^ 2 / 8) ^ 2 - 7 / 10 * ((1 - t ^ 2 / 8) * t ^ 4) + t ^ 8 / 16 ≤ 1 + s := by
      have ht4_eq : t ^ 4 = (1 - s ^ 2) ^ 2 := by rw [← ht2_eq]; ring
      have ht8_eq : t ^ 8 = (1 - s ^ 2) ^ 4 := by rw [← ht2_eq]; ring
      rw [ht2_eq, ht4_eq, ht8_eq]
      have hfactor : 1 + s - (2 * (1 - (1 - s ^ 2) / 8) ^ 2 -
          7 / 10 * ((1 - (1 - s ^ 2) / 8) * (1 - s ^ 2) ^ 2) + (1 - s ^ 2) ^ 4 / 16) =
          (s - 1) ^ 2 * (3 + 166 * s + 117 * s ^ 2 + 24 * s ^ 4 +
            s ^ 3 * (68 - 20 * s ^ 2 - 10 * s ^ 3)) / 160 := by ring
      have h68 : 0 ≤ 68 - 20 * s ^ 2 - 10 * s ^ 3 := by
        have : s ^ 2 ≤ 1 := by nlinarith
        have : s ^ 3 ≤ 1 := by nlinarith
        linarith
      have hnum : 0 ≤ (s - 1) ^ 2 * (3 + 166 * s + 117 * s ^ 2 + 24 * s ^ 4 +
          s ^ 3 * (68 - 20 * s ^ 2 - 10 * s ^ 3)) / 160 := by positivity
      linarith
    rw [h1, hsqrt2_sq]
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma D_upper_bound {t : ℝ} (ht : |t| ≤ 1) :
    D t ≤ Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 := by
  unfold D
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have hsqrt1 : Real.sqrt (1 - t ^ 2) ≤ 1 - t ^ 2 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_nonneg (t ^ 2)]⟩
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2 := by
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, ?_⟩
  have hsq : (Real.sqrt 2 - Real.sqrt 2 / 8 * t ^ 2) ^ 2 =
      Real.sqrt 2 ^ 2 * (1 - t ^ 2 / 4 + t ^ 4 / 64) := by ring
  rw [hsq, hsqrt2_sq]
  nlinarith [sq_nonneg (t ^ 2)]

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → W1 f ≤ 1 / 2 → |ρ| ≤ 1 / 4 →
      0 ≤ deficit ρ f := by
  intro N f ρ hbal hbdd hW1 hρ
  unfold deficit
  have hρ_abs : |ρ| ≤ 1 := by linarith
  have hρ2_le1 : ρ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hρ_abs]
  have hρ2_le : ρ ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp hρ]
  have hE2 : expect (fun x => (noiseOp ρ f x) ^ 2) ≤ ρ ^ 2 * (1 + ρ ^ 2) / 2 := by
    have h := expect_sq_noiseOp_le_deg hbal hbdd hρ2_le1
    have hdiff : ρ ^ 2 * W1 f + ρ ^ 4 * (1 - W1 f) ≤ ρ ^ 2 * (1 / 2) + ρ ^ 4 * (1 - 1 / 2) := by
      have : ρ ^ 4 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
      nlinarith
    linarith
  let r₁ : ℝ := 1 / Real.sqrt 3
  let r₂ : ℝ := Real.sqrt 3 * ρ
  have hr1_sq : r₁ ^ 2 = 1 / 3 := by
    dsimp [r₁]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr2_sq : r₂ ^ 2 = 3 * ρ ^ 2 := by
    dsimp [r₂]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hr2_sq_le1 : r₂ ^ 2 ≤ 1 := by
    rw [hr2_sq]; linarith
  have hcomp : ∀ x, noiseOp ρ f x = noiseOp r₁ (noiseOp r₂ f) x := by
    intro x
    rw [noiseOp_comp]
    have hr12 : r₁ * r₂ = ρ := by
      dsimp [r₁, r₂]
      have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    rw [hr12]
  have hE4_bonami : expect (fun x => (noiseOp ρ f x) ^ 4) ≤
      (expect (fun x => (noiseOp r₂ f x) ^ 2)) ^ 2 := by
    simp_rw [hcomp]
    exact bonami_two_four N r₁ hr1_sq.le (noiseOp r₂ f)
  have hE2_r2 : expect (fun x => (noiseOp r₂ f x) ^ 2) ≤
      3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2 := by
    have h := expect_sq_noiseOp_le_deg hbal hbdd hr2_sq_le1
    rw [hr2_sq] at h
    have hr2_pow4 : r₂ ^ 4 = (3 * ρ ^ 2) ^ 2 := by
      calc r₂ ^ 4 = (r₂ ^ 2) ^ 2 := by ring
        _ = (3 * ρ ^ 2) ^ 2 := by rw [hr2_sq]
    rw [hr2_pow4] at h
    have hdiff : 3 * ρ ^ 2 * W1 f + (3 * ρ ^ 2) ^ 2 * (1 - W1 f) ≤
        3 * ρ ^ 2 * (1 / 2) + (3 * ρ ^ 2) ^ 2 * (1 - 1 / 2) := by
      have : (3 * ρ ^ 2) ^ 2 ≤ 3 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
      nlinarith
    linarith
  have hE2_r2_nonneg : 0 ≤ expect (fun x => (noiseOp r₂ f x) ^ 2) := by
    unfold expect
    exact div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (by positivity)
  have hE4 : expect (fun x => (noiseOp ρ f x) ^ 4) ≤ (3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2) ^ 2 :=
    hE4_bonami.trans (pow_le_pow_left₀ hE2_r2_nonneg hE2_r2 2)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hED : Real.sqrt 2 - Real.sqrt 2 / 8 * expect (fun x => (noiseOp ρ f x) ^ 2) -
      1 / 4 * expect (fun x => (noiseOp ρ f x) ^ 4) ≤ expect (fun x => D (noiseOp ρ f x)) := by
    unfold expect
    have hsum : ∑ x : Fin N → Bool, (Real.sqrt 2 - Real.sqrt 2 / 8 * (noiseOp ρ f x) ^ 2 -
        1 / 4 * (noiseOp ρ f x) ^ 4) ≤ ∑ x : Fin N → Bool, D (noiseOp ρ f x) :=
      Finset.sum_le_sum fun x _ => D_lower_bound (abs_noiseOp_le_one hρ_abs hbdd x)
    have hL : (∑ x : Fin N → Bool, (Real.sqrt 2 - Real.sqrt 2 / 8 * (noiseOp ρ f x) ^ 2 -
        1 / 4 * (noiseOp ρ f x) ^ 4)) / (2 : ℝ) ^ N =
        Real.sqrt 2 - Real.sqrt 2 / 8 * ((∑ x, (noiseOp ρ f x) ^ 2) / (2 : ℝ) ^ N) -
          1 / 4 * ((∑ x, (noiseOp ρ f x) ^ 4) / (2 : ℝ) ^ N) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      push_cast
      rw [sub_div, sub_div, mul_div_cancel_left₀ _ h2N.ne', mul_div_assoc', mul_div_assoc']
    rw [← hL]
    exact div_le_div_of_nonneg_right hsum h2N.le
  have hD_rho : D |ρ| ≤ Real.sqrt 2 - Real.sqrt 2 / 8 * ρ ^ 2 := by
    have h := D_upper_bound (t := |ρ|) (by simpa using hρ_abs)
    simpa [sq_abs] using h
  have hsqrt2_ge : (7 : ℝ) / 5 ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hineq : 1 / 4 * (3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2) ^ 2 ≤
      Real.sqrt 2 / 8 * (ρ ^ 2 - ρ ^ 2 * (1 + ρ ^ 2) / 2) := by
    have hfactor1 : 1 / 4 * (3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2) ^ 2 =
        ρ ^ 2 * (9 * ρ ^ 2 * (1 + 3 * ρ ^ 2) ^ 2 / 16) := by ring
    have hfactor2 : Real.sqrt 2 / 8 * (ρ ^ 2 - ρ ^ 2 * (1 + ρ ^ 2) / 2) =
        ρ ^ 2 * (Real.sqrt 2 * (1 - ρ ^ 2) / 16) := by ring
    rw [hfactor1, hfactor2]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ρ)
    have hL : 9 * ρ ^ 2 * (1 + 3 * ρ ^ 2) ^ 2 ≤ 9 * (1 / 16) * (1 + 3 * (1 / 16)) ^ 2 := by
      have h1 : 0 ≤ 9 * ρ ^ 2 := by positivity
      have h2 : 0 ≤ 1 + 3 * ρ ^ 2 := by positivity
      nlinarith
    have hR : 7 / 5 * (1 - 1 / 16) ≤ Real.sqrt 2 * (1 - ρ ^ 2) := by
      have : 0 ≤ 1 - ρ ^ 2 := by linarith
      nlinarith
    linarith
  have hE2_coeff : Real.sqrt 2 / 8 * expect (fun x => (noiseOp ρ f x) ^ 2) ≤
      Real.sqrt 2 / 8 * (ρ ^ 2 * (1 + ρ ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hE2 (by positivity)
  have hE4_coeff : 1 / 4 * expect (fun x => (noiseOp ρ f x) ^ 4) ≤
      1 / 4 * (3 * ρ ^ 2 * (1 + 3 * ρ ^ 2) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hE4 (by positivity)
  linarith
