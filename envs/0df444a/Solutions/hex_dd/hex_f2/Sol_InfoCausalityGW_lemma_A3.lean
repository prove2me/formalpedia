-- Prove2me | solution 1 for InfoCausalityGW.lemma_A3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:20:23.979604+00:00
-- url     : https://prove2.me/submissions/9a3193c0-cb07-4eb9-9708-9aa4560a4349

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples
import Theorems.hex_12.hex_b1.Thm_InfoCausalityGW_eq_A1
import Theorems.hex_ce.hex_9a.Thm_InfoCausalityGW_proposition_A1

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace InfoCausalityGW.LocalBound

/-- `π a j = a 0 ⋯ a j`. -/
noncomputable def pr (a : ℕ → ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range (j + 1), a i

lemma pr_nonneg (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (j : ℕ) : 0 ≤ pr a j :=
  Finset.prod_nonneg fun i _ => ha0 i

lemma pr_le_one (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (j : ℕ) : pr a j ≤ 1 :=
  Finset.prod_le_one (fun i _ => ha0 i) (fun i _ => ha1 i)

lemma pr_succ (a : ℕ → ℝ) (j : ℕ) : pr a (j + 1) = pr a j * a (j + 1) := by
  unfold pr
  rw [Finset.prod_range_succ]

lemma sum_le_pr (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), a i - j ≤ pr a j := by
  intro j
  induction j with
  | zero => simp [pr]
  | succ j ih =>
    rw [Finset.sum_range_succ, pr_succ]
    have h1 := pr_le_one a ha0 ha1 j
    have h2 := ha1 (j + 1)
    have h3 := pr_nonneg a ha0 j
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- The upper bounds `g_y = π_{m-1-y} - [y ≥ 1] π_{m-y}`. -/
noncomputable def gb (m : ℕ) (a : ℕ → ℝ) (y : ℕ) : ℝ :=
  pr a (m - 1 - y) - (if 1 ≤ y then pr a (m - y) else 0)

lemma gb_nonneg (m : ℕ) (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (y : ℕ)
    (hy : y < m) : 0 ≤ gb m a y := by
  unfold gb
  split_ifs with h
  · have : m - y = (m - 1 - y) + 1 := by omega
    rw [this, pr_succ]
    have := pr_nonneg a ha0 (m - 1 - y)
    nlinarith [ha1 (m - 1 - y + 1)]
  · simp only [sub_zero]
    exact pr_nonneg a ha0 _

lemma gb_sum (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ) :
    ∑ y ∈ Finset.range m, gb m a y = a 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h0 : gb (n + 1) a 0 = pr a n := by simp [gb]
  have hs : ∀ y ∈ Finset.range n, gb (n + 1) a (y + 1) =
      (fun j => pr a j - pr a (j + 1)) (n - 1 - y) := by
    intro y hy
    rw [Finset.mem_range] at hy
    simp only [gb, if_pos (by omega : 1 ≤ y + 1)]
    have e1 : n + 1 - 1 - (y + 1) = n - 1 - y := by omega
    have e2 : n + 1 - (y + 1) = n - 1 - y + 1 := by omega
    rw [e1, e2]
  rw [Finset.sum_congr rfl hs, Finset.sum_range_reflect (fun j => pr a j - pr a (j + 1)) n,
    Finset.sum_range_sub', h0]
  simp [pr]

/-- Column sums of the coefficients: `∑_x M_{x,y} a_x = ∑_{x < m-y} a_x - [y ≥ 1] a_{m-y}`. -/
lemma coeff_col (m : ℕ) (a : ℕ → ℝ) (y : ℕ) (hy : y < m) :
    ∑ i ∈ Finset.range m, coeffM m (i + 1) (y + 1) * a i =
      ∑ i ∈ Finset.range (m - y), a i - (if 1 ≤ y then a (m - y) else 0) := by
  have hpt : ∀ i, coeffM m (i + 1) (y + 1) * a i =
      (if i < m - y then a i else 0) - (if i = m - y then a i else 0) := by
    intro i
    unfold coeffM
    rcases lt_trichotomy i (m - y) with h | h | h
    · have h1 : i + 1 + (y + 1) ≤ m + 1 := by omega
      have h2 : i ≠ m - y := by omega
      simp only [h, h1, h2, if_true, if_false]
      ring
    · subst h
      have h1 : ¬ (m - y + 1 + (y + 1) ≤ m + 1) := by omega
      have h2 : m - y + 1 + (y + 1) = m + 2 := by omega
      rw [if_neg h1, if_pos h2, if_neg (lt_irrefl _), if_pos rfl]
      ring
    · have h1 : ¬ (i + 1 + (y + 1) ≤ m + 1) := by omega
      have h2 : ¬ (i + 1 + (y + 1) = m + 2) := by omega
      have h3 : ¬ (i < m - y) := by omega
      have h4 : i ≠ m - y := by omega
      simp only [h1, h2, h3, h4, if_true, if_false]
      ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_ite_eq']
  have hf : (Finset.range m).filter (fun i => i < m - y) = Finset.range (m - y) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf]
  congr 1
  by_cases h : 1 ≤ y
  · rw [if_pos (by simp only [Finset.mem_range]; omega), if_pos h]
  · rw [if_neg (by simp only [Finset.mem_range]; omega), if_neg h]

lemma col_le (m : ℕ) (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (y : ℕ)
    (hy : y < m) :
    ∑ i ∈ Finset.range m, coeffM m (i + 1) (y + 1) * a i - ((m : ℝ) - (y + 1)) ≤
      gb m a y := by
  rw [coeff_col m a y hy]
  have hj := sum_le_pr a ha0 ha1 (m - 1 - y)
  have e : m - 1 - y + 1 = m - y := by omega
  rw [e] at hj
  have ec : ((m - 1 - y : ℕ) : ℝ) = (m : ℝ) - (y + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [ec] at hj
  unfold gb
  split_ifs with h
  · have e2 : m - y = (m - 1 - y) + 1 := by omega
    have hpr : pr a (m - y) ≤ a (m - y) := by
      rw [e2, pr_succ]
      have := pr_le_one a ha0 ha1 (m - 1 - y)
      have := ha0 (m - 1 - y + 1)
      nlinarith
    linarith
  · linarith

/-- **Local bound** of the `I_mm22` functional on deterministic behaviours. -/
lemma det_bound (m : ℕ) (hm : 1 ≤ m) (α β : Fin m → Fin 2) :
    Imm22 m (detBehavior α β) ≤ 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set a : ℕ → ℝ := fun i => if h : i < m then (if α ⟨i, h⟩ = 0 then 1 else 0) else 0 with ha
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i; simp only [ha]; split_ifs <;> norm_num
  have ha1 : ∀ i, a i ≤ 1 := by
    intro i; simp only [ha]; split_ifs <;> norm_num
  set B : Fin m → ℝ := fun y => if β y = 0 then 1 else 0 with hB
  have hD00 : ∀ x y : Fin m, detBehavior α β 0 0 x y = a x.val * B y := by
    intro x y
    simp only [detBehavior, ha, hB, dif_pos x.isLt, Fin.eta, eq_comm]
  have hmB : ∀ y, margB (detBehavior α β) 0 y = B y := by
    intro y
    unfold margB
    have : ∀ x : Fin m, ∑ a', detBehavior α β a' 0 x y = B y := by
      intro x
      simp only [detBehavior, hB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, eq_comm]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmA : margA (detBehavior α β) 0 ⟨0, by omega⟩ = a 0 := by
    unfold margA
    have : ∀ y : Fin m, ∑ b', detBehavior α β 0 b' ⟨0, by omega⟩ y = a 0 := by
      intro y
      simp only [detBehavior, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      simp only [ha, dif_pos (show 0 < m by omega)]
      by_cases h : α ⟨0, by omega⟩ = 0
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  unfold Imm22
  rw [dif_pos (by omega : 0 < m), hmA]
  simp only [hD00, hmB]
  -- reorganize column by column
  have hcol : ∀ y : Fin m, ∑ x : Fin m, coeffM m (x.val + 1) (y.val + 1) * (a x.val * B y) =
      B y * ∑ i ∈ Finset.range m, coeffM m (i + 1) (y.val + 1) * a i := by
    intro y
    rw [Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => coeffM m (i + 1) (y.val + 1) * (a i * B y)) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [Finset.sum_comm]
  simp only [hcol]
  have hgb : ∀ y : Fin m, B y * ∑ i ∈ Finset.range m, coeffM m (i + 1) (y.val + 1) * a i -
      ((m : ℝ) - (y.val + 1)) * B y ≤ gb m a y.val := by
    intro y
    have h1 := col_le m a ha0 ha1 y.val y.isLt
    have h2 := gb_nonneg m a ha0 ha1 y.val y.isLt
    have hB0 : 0 ≤ B y := by simp only [hB]; split_ifs <;> norm_num
    have hB1 : B y ≤ 1 := by simp only [hB]; split_ifs <;> norm_num
    nlinarith
  have hsum : ∑ y : Fin m, (B y * ∑ i ∈ Finset.range m, coeffM m (i + 1) (y.val + 1) * a i -
      ((m : ℝ) - (y.val + 1)) * B y) ≤ ∑ y : Fin m, gb m a y.val :=
    Finset.sum_le_sum fun y _ => hgb y
  rw [Finset.sum_sub_distrib] at hsum
  rw [Fin.sum_univ_eq_sum_range (fun y => gb m a y) m, gb_sum m hm a] at hsum
  linarith


/-! ### Linearity of the functional and the local bound on `L` -/

lemma margB_lin {m : ℕ} (P Q : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)) (s t : ℝ) (b : Fin 2)
    (y : Fin m) : margB (s • P + t • Q) b y = s * margB P b y + t * margB Q b y := by
  unfold margB
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma margA_lin {m : ℕ} (P Q : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)) (s t : ℝ) (a : Fin 2)
    (x : Fin m) : margA (s • P + t • Q) a x = s * margA P a x + t * margA Q a x := by
  unfold margA
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma Imm22_lin (m : ℕ) (P Q : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)) (s t : ℝ) :
    Imm22 m (s • P + t • Q) = s * Imm22 m P + t * Imm22 m Q := by
  unfold Imm22
  simp only [margB_lin, margA_lin]
  have h1 : ∑ x : Fin m, ∑ y : Fin m, coeffM m (x.val + 1) (y.val + 1) * (s • P + t • Q) 0 0 x y =
      s * (∑ x : Fin m, ∑ y : Fin m, coeffM m (x.val + 1) (y.val + 1) * P 0 0 x y) +
        t * (∑ x : Fin m, ∑ y : Fin m, coeffM m (x.val + 1) (y.val + 1) * Q 0 0 x y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∑ y : Fin m, ((m : ℝ) - (y.val + 1)) * (s * margB P 0 y + t * margB Q 0 y) =
      s * (∑ y : Fin m, ((m : ℝ) - (y.val + 1)) * margB P 0 y) +
        t * (∑ y : Fin m, ((m : ℝ) - (y.val + 1)) * margB Q 0 y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h1, h2]
  split_ifs
  · ring
  · ring

lemma local_bound (m : ℕ) (hm : 1 ≤ m) (P : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2))
    (hP : P ∈ LocalSet) : Imm22 m P ≤ 0 := by
  have hconv : Convex ℝ {P : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2) | Imm22 m P ≤ 0} := by
    intro P1 h1 P2 h2 s t hs ht hst
    show Imm22 m (s • P1 + t • P2) ≤ 0
    rw [Imm22_lin]
    have e1 := mul_le_mul_of_nonneg_left (show Imm22 m P1 ≤ 0 from h1) hs
    have e2 := mul_le_mul_of_nonneg_left (show Imm22 m P2 ≤ 0 from h2) ht
    linarith
  refine (convexHull_min ?_ hconv) hP
  rintro _ ⟨⟨α, β⟩, rfl⟩
  exact det_bound m hm α β

/-! ### Completing a local behaviour by a deterministic outcome on the missing inputs -/

lemma complete_local {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [DecidableEq IB] [DecidableEq OB] (Y' : Finset IB) (y₁ : IB) (hy₁ : y₁ ∈ Y') (b₁ : OB) (R : Behavior IA Y' OA OB)
    (hR : R ∈ LocalSet) :
    (fun a b x y => if h : y ∈ Y' then R a b x ⟨y, h⟩
      else (if b = b₁ then 1 else 0) * ∑ b', R a b' x ⟨y₁, hy₁⟩ : Behavior IA IB OA OB) ∈
      LocalSet := by
  set C : Behavior IA Y' OA OB → Behavior IA IB OA OB := fun R a b x y =>
    if h : y ∈ Y' then R a b x ⟨y, h⟩
    else (if b = b₁ then 1 else 0) * ∑ b', R a b' x ⟨y₁, hy₁⟩ with hC
  show C R ∈ LocalSet
  have hconv : Convex ℝ {R : Behavior IA Y' OA OB | C R ∈ LocalSet} := by
    intro R1 h1 R2 h2 s t hs ht hst
    have : C (s • R1 + t • R2) = s • C R1 + t • C R2 := by
      funext a b x y
      simp only [hC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : y ∈ Y'
      · simp only [dif_pos h]
      · simp only [dif_neg h]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    show C (s • R1 + t • R2) ∈ LocalSet
    rw [this]
    exact (convex_convexHull ℝ _) h1 h2 hs ht hst
  have hdet : ∀ (α : IA → OA) (β : Y' → OB), C (detBehavior α β) =
      detBehavior α (fun y => if h : y ∈ Y' then β ⟨y, h⟩ else b₁) := by
    intro α β
    funext a b x y
    simp only [hC, detBehavior]
    by_cases h : y ∈ Y'
    · simp only [dif_pos h]
      congr
    · simp only [dif_neg h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      split_ifs <;> rfl
  refine (convexHull_min ?_ hconv) hR
  rintro _ ⟨⟨α, β⟩, rfl⟩
  show C (detBehavior α β) ∈ LocalSet
  rw [hdet]
  exact subset_convexHull ℝ _ ⟨(α, _), rfl⟩

/-! ### Non-signalling consequences -/

lemma gw_ns {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] (n : ℕ)
    (P : Behavior IA IB OA OB) (hP : P ∈ (GW n : Set (Behavior IA IB OA OB))) :
    IsNonSignaling P := by
  induction n with
  | zero =>
    have h := (InfoCausalityGW.eq_A1 (IA := IA) (IB := IB) (OA := OA) (OB := OB)).2.2
    rw [h] at hP
    exact hP
  | succ n ih =>
    exact ih ((InfoCausalityGW.eq_A1 (IA := IA) (IB := IB) (OA := OA) (OB := OB)).2.1 n hP)

lemma margB_eq {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (b : OB) (x : IA) (y : IB) :
    margB P b y = ∑ a, P a b x y := by
  unfold margB
  have : ∀ x', ∑ a, P a b x' y = ∑ a, P a b x y := fun x' => hP.2.2.1 b x' x y
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card IA : ℝ) ≠ 0 := by positivity
  field_simp

lemma margA_eq {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IB] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (a : OA) (x : IA) (y : IB) :
    margA P a x = ∑ b, P a b x y := by
  unfold margA
  have : ∀ y', ∑ b, P a b x y' = ∑ b, P a b x y := fun y' => hP.2.2.2 a x y' y
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card IB : ℝ) ≠ 0 := by positivity
  field_simp

lemma sum_ite_ne {m : ℕ} (k : Fin m) (f : Fin m → ℝ) :
    ∑ y, (if y = k then 0 else f y) = ∑ y, f y - f k := by
  have : ∀ y, (if y = k then 0 else f y) = f y - (if y = k then f y else 0) := by
    intro y; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp


/-- The local set is closed under exchanging the parties. -/
lemma local_swap {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    (P : Behavior IA IB OA OB) (hP : P ∈ LocalSet) :
    P.swap ∈ (LocalSet : Set (Behavior IB IA OB OA)) := by
  have hconv : Convex ℝ
      {P : Behavior IA IB OA OB | P.swap ∈ (LocalSet : Set (Behavior IB IA OB OA))} := by
    intro P1 h1 P2 h2 s t hs ht hst
    have : (s • P1 + t • P2).swap = s • P1.swap + t • P2.swap := by
      funext b a y x
      rfl
    show (s • P1 + t • P2).swap ∈ LocalSet
    rw [this]
    exact (convex_convexHull ℝ _) h1 h2 hs ht hst
  refine convexHull_min ?_ hconv hP
  rintro _ ⟨⟨α, β⟩, rfl⟩
  show (detBehavior α β).swap ∈ LocalSet
  have : (detBehavior α β).swap = detBehavior β α := by
    funext b a y x
    simp only [Behavior.swap, detBehavior, mul_comm]
  rw [this]
  exact subset_convexHull ℝ _ ⟨(β, α), rfl⟩

end InfoCausalityGW.LocalBound

open InfoCausalityGW.LocalBound

/-- **Lemma A3** (Alice completions; arXiv:2610.06604v1, p. 16). For `P ∈ GW_{m−2}` in the
`(m, m, 2, 2)` scenario, `I_mm22(P) ≤ 1 − p^A_1`. -/
theorem solution (m : ℕ) (hm : 2 ≤ m) (P : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2))
    (hP : P ∈ (GW (m - 2) : Set (Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)))) :
    Imm22 m P ≤ 1 - margA P 0 ⟨0, by omega⟩ := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hNS := gw_ns (m - 2) P hP
  have hres := ((InfoCausalityGW.proposition_A1 (IA := Fin m) (IB := Fin m) (OA := Fin 2)
    (OB := Fin 2)).2 (m - 2) P hP).1
  set x₀ : Fin m := ⟨0, by omega⟩ with hx₀
  set x₁ : Fin m := ⟨1, by omega⟩ with hx₁
  have hx01 : x₁ ≠ x₀ := by
    intro h
    rw [hx₀, hx₁, Fin.mk.injEq] at h
    omega
  set X' : Finset (Fin m) := Finset.univ.erase x₀ with hX'
  have hmem : ∀ x, x ∈ X' ↔ x ≠ x₀ := fun x => by simp [hX']
  have hx₁X : x₁ ∈ X' := (hmem x₁).mpr hx01
  have hcard : X'.card ≤ m - 2 + 1 := by
    rw [hX', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hR := local_swap _ (hres X' hcard)
  have hQB := complete_local X' x₁ hx₁X 0 (restrictA P X').swap hR
  have hQ := local_swap _ hQB
  have hb := local_bound m (by omega) _ hQ
  set Q : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2) := fun a b x y =>
    if h : x ∈ X' then P a b x y else (if a = 0 then 1 else 0) * ∑ a', P a' b x₁ y with hQdef
  have hQeq : Behavior.swap (fun b a y x => if h : x ∈ X' then (restrictA P X').swap b a y ⟨x, h⟩
      else (if a = 0 then 1 else 0) * ∑ a', (restrictA P X').swap b a' y ⟨x₁, hx₁X⟩ :
        Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)) = Q := by
    funext a b x y
    rfl
  rw [hQeq] at hb
  -- the entries of `Q`
  have hQ00 : ∀ x y, Q 0 0 x y = P 0 0 x y + (if x = x₀ then P 1 0 x₀ y else 0) := by
    intro x y
    by_cases h : x = x₀
    · have h' : x ∉ X' := fun hh => (hmem x).mp hh h
      simp only [hQdef, dif_neg h', if_pos h, if_true, one_mul]
      rw [h, hNS.2.2.1 0 x₁ x₀ y, Fin.sum_univ_two]
    · simp only [hQdef, dif_pos ((hmem x).mpr h), if_neg h, add_zero]
  have hcol : ∀ x y, ∑ a, Q a 0 x y = ∑ a, P a 0 x₀ y := by
    intro x y
    by_cases h : x = x₀
    · have h' : x ∉ X' := fun hh => (hmem x).mp hh h
      simp only [hQdef, dif_neg h']
      rw [← Finset.sum_mul, Fin.sum_univ_two]
      simp only [Fin.isValue, if_true, one_ne_zero, if_false, add_zero, one_mul]
      exact hNS.2.2.1 0 x₁ x₀ y
    · simp only [hQdef, dif_pos ((hmem x).mpr h)]
      exact hNS.2.2.1 0 x x₀ y
  have hQB' : ∀ y, margB Q 0 y = margB P 0 y := by
    intro y
    rw [margB_eq P hNS 0 x₀ y]
    have : margB Q 0 y = (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ x, ∑ a, Q a 0 x y := rfl
    rw [this]
    simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hrowA : ∀ y, ∑ b, Q 0 b x₀ y = 1 := by
    intro y
    have h' : x₀ ∉ X' := fun hh => (hmem x₀).mp hh rfl
    simp only [hQdef, dif_neg h', if_true, one_mul]
    rw [Finset.sum_comm]
    exact hNS.2.1 x₁ y
  have hQA : margA Q 0 x₀ = 1 := by
    have : margA Q 0 x₀ = (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ y, ∑ b, Q 0 b x₀ y := rfl
    rw [this]
    simp only [hrowA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hcoeff : ∀ y : Fin m, coeffM m (x₀.val + 1) (y.val + 1) = 1 := by
    intro y
    unfold coeffM
    rw [if_pos (by simp only [hx₀]; omega)]
  have hval : Imm22 m Q = Imm22 m P + margA P 0 x₀ + ∑ y, P 1 0 x₀ y - 1 := by
    unfold Imm22
    rw [dif_pos (by omega : 0 < m), dif_pos (by omega : 0 < m)]
    rw [← hx₀, hQA]
    simp only [hQB', hQ00, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    have hpull : ∀ x : Fin m, ∑ y : Fin m,
        (if x = x₀ then coeffM m (x.val + 1) (y.val + 1) * P 1 0 x₀ y else 0) =
          if x = x₀ then ∑ y : Fin m, coeffM m (x.val + 1) (y.val + 1) * P 1 0 x₀ y else 0 := by
      intro x
      split_ifs <;> simp
    simp only [hpull, Finset.sum_ite_eq', Finset.mem_univ, if_true, hcoeff, one_mul]
    ring
  have hnn : 0 ≤ ∑ y, P 1 0 x₀ y := Finset.sum_nonneg fun y _ => hNS.1 _ _ _ _
  rw [hval] at hb
  linarith
