-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-29T00:43:27.680065+00:00
-- url     : https://prove2.me/submissions/31092b5c-c1f6-4280-8fae-5e705a9a6562

import Mathlib

/-!
This file is assembled from the modules
  P2M.SampQueryLB.RateWindow.FastPart
  P2M.SampQueryLB.RateWindow.LemmaB2
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.RateWindow.FastPart ====================

section

/-!
# Decay of the fast part of a power sum (Lemma B.2)

Zhou, Suzuki, arXiv:2611.05813, Lemma B.2 (p. 93): for nodes `x_j ∈ [0, 1/4] ∪ [3/4, 1]` and
real coefficients `d_j`, if the power sums `F_l = Σ_j d_j x_j^l` satisfy `|F_l| ≤ B` for
`l < Q` (`Q` the number of terms), then the fast part `H_m = Σ_{x_j ≤ 1/4} d_j x_j^m` satisfies
`|H_m| ≤ B 24^Q 3^{-m}`.

The proof here uses the sums `N(ws, a) = Σ_j d_j x_j^a Π_{w ∈ ws} (x_j − w)`, which satisfy
`N(w :: ws, a) = N(ws, a+1) − w N(ws, a)`.

* Eliminating nodes (`abs_nsum_append_le`): bounds on `N(base, a)` for `a < n` give bounds on
  `N(pre ++ base, a)` for `a + |pre| < n`.
* Eliminating every node gives `0`; putting the fast nodes `z ≤ 1/4` back one at a time turns a
  bound `C 3^{-a}` into `12 C 3^{-a}` (`decay_step`).
* The sum over the fast terms alone, with all slow nodes eliminated, equals the full one; putting
  a slow node `y ≥ 3/4` back turns a bound `C 3^{-a}` into `(12/5) C 3^{-a}` (`unelim_step`),
  because `u_a = (u_{a+1} − v_a)/y` can be iterated and the tail is `O(4^{-a} 3^{-N})`.
-/

namespace SampQueryLB.Dev.RateWindow

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- `N(ws, a) = Σ_j d_j x_j^a Π_{w ∈ ws} (x_j − w)`. -/
def nsum (d x : ι → ℝ) (ws : List ℝ) (a : ℕ) : ℝ :=
  ∑ j, d j * x j ^ a * (ws.map fun w => x j - w).prod

lemma nsum_nil (d x : ι → ℝ) (a : ℕ) : nsum d x [] a = ∑ j, d j * x j ^ a := by
  simp [nsum]

lemma nsum_cons (d x : ι → ℝ) (w : ℝ) (ws : List ℝ) (a : ℕ) :
    nsum d x (w :: ws) a = nsum d x ws (a + 1) - w * nsum d x ws a := by
  simp only [nsum, List.map_cons, List.prod_cons, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Eliminating the nodes `pre` (of absolute value at most `c`) costs a factor `(1 + c)` each and
one sample each. -/
lemma abs_nsum_append_le (d x : ι → ℝ) {c B : ℝ} (hc : 0 ≤ c) (base : List ℝ) (n : ℕ)
    (h0 : ∀ a < n, |nsum d x base a| ≤ B) :
    ∀ pre : List ℝ, (∀ w ∈ pre, |w| ≤ c) → ∀ a, a + pre.length < n →
      |nsum d x (pre ++ base) a| ≤ (1 + c) ^ pre.length * B := by
  intro pre
  induction pre with
  | nil =>
    intro _ a ha
    simpa using h0 a (by simpa using ha)
  | cons w ws ih =>
    intro hw a ha
    have hws : ∀ v ∈ ws, |v| ≤ c := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    have hwc : |w| ≤ c := hw w (by simp)
    simp only [List.length_cons] at ha
    rw [List.cons_append, nsum_cons]
    have h1 := ih hws (a + 1) (by omega)
    have h2 := ih hws a (by omega)
    have h3 : |w * nsum d x (ws ++ base) a| ≤ c * ((1 + c) ^ ws.length * B) := by
      rw [abs_mul]
      exact mul_le_mul hwc h2 (abs_nonneg _) hc
    calc |nsum d x (ws ++ base) (a + 1) - w * nsum d x (ws ++ base) a|
        ≤ |nsum d x (ws ++ base) (a + 1)| + |w * nsum d x (ws ++ base) a| := abs_sub _ _
      _ ≤ (1 + c) ^ ws.length * B + c * ((1 + c) ^ ws.length * B) := add_le_add h1 h3
      _ = (1 + c) ^ (ws.length + 1) * B := by ring

/-- Putting a fast node `z ∈ [0, 1/4]` back. -/
lemma decay_step {U U' : ℕ → ℝ} {z C : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 4)
    (hrec : ∀ a, U a = U' (a + 1) - z * U' a) (hU : ∀ a, |U a| ≤ C * (1 / 3) ^ a)
    (h0 : |U' 0| ≤ 12 * C) : ∀ a, |U' a| ≤ 12 * C * (1 / 3) ^ a := by
  intro a
  induction a with
  | zero => simpa using h0
  | succ a ih =>
    have h1 : U' (a + 1) = U a + z * U' a := by rw [hrec a]; ring
    have h2 : |z * U' a| ≤ 1 / 4 * (12 * C * (1 / 3) ^ a) := by
      rw [abs_mul, abs_of_nonneg hz0]
      exact mul_le_mul hz ih (abs_nonneg _) (by norm_num)
    calc |U' (a + 1)| = |U a + z * U' a| := by rw [h1]
      _ ≤ |U a| + |z * U' a| := abs_add_le _ _
      _ ≤ C * (1 / 3) ^ a + 1 / 4 * (12 * C * (1 / 3) ^ a) := add_le_add (hU a) h2
      _ = 12 * C * (1 / 3) ^ (a + 1) := by ring

/-- Putting a slow node `y ≥ 3/4` back. -/
lemma unelim_step {u v : ℕ → ℝ} {y C A : ℝ} (hy : 3 / 4 ≤ y) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hrec : ∀ a, v a = u (a + 1) - y * u a) (hv : ∀ a, |v a| ≤ C * (1 / 3) ^ a)
    (hu : ∀ a, |u a| ≤ A * (1 / 4) ^ a) : ∀ a, |u a| ≤ 12 / 5 * C * (1 / 3) ^ a := by
  have hy0 : 0 < y := by linarith
  have key : ∀ N a, |u a| ≤ 12 / 5 * C * (1 / 3) ^ a + A * (1 / 4) ^ a * (1 / 3) ^ N := by
    intro N
    induction N with
    | zero =>
      intro a
      have h1 := hu a
      have h2 : 0 ≤ 12 / 5 * C * (1 / 3 : ℝ) ^ a := by positivity
      simp only [pow_zero, mul_one]
      linarith
    | succ N ih =>
      intro a
      have h1 : y * u a = u (a + 1) - v a := by rw [hrec a]; ring
      have h2 : |u a| ≤ 4 / 3 * (|u (a + 1)| + |v a|) := by
        have h3 : y * |u a| ≤ |u (a + 1)| + |v a| := by
          calc y * |u a| = |y * u a| := by rw [abs_mul, abs_of_pos hy0]
            _ = |u (a + 1) - v a| := by rw [h1]
            _ ≤ |u (a + 1)| + |v a| := abs_sub _ _
        nlinarith [abs_nonneg (u a), abs_nonneg (u (a + 1)), abs_nonneg (v a)]
      have h3 := ih (a + 1)
      have h4 := hv a
      calc |u a| ≤ 4 / 3 * (|u (a + 1)| + |v a|) := h2
        _ ≤ 4 / 3 * ((12 / 5 * C * (1 / 3) ^ (a + 1) + A * (1 / 4) ^ (a + 1) * (1 / 3) ^ N) +
              C * (1 / 3) ^ a) := by linarith
        _ = 12 / 5 * C * (1 / 3) ^ a + A * (1 / 4) ^ a * (1 / 3) ^ (N + 1) := by ring
  intro a
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 ≤ A * (1 / 4 : ℝ) ^ a := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (A * (1 / 4 : ℝ) ^ a + 1) by positivity) (show (1 / 3 : ℝ) < 1 by norm_num)
  have h1 : A * (1 / 4 : ℝ) ^ a * (1 / 3) ^ N ≤ ε := by
    have h2 : (A * (1 / 4 : ℝ) ^ a + 1) * (1 / 3) ^ N ≤ ε := by
      have h3 := (lt_div_iff₀ (by positivity : 0 < A * (1 / 4 : ℝ) ^ a + 1)).1 hN
      linarith
    have h4 : (0 : ℝ) ≤ (1 / 3) ^ N := by positivity
    nlinarith
  linarith [key N a]

/-- `|Π_{w ∈ ws} (t − w)| ≤ 1` when every factor has absolute value at most one. -/
lemma abs_prod_map_sub_le_one (t : ℝ) (ws : List ℝ) (h : ∀ w ∈ ws, |t - w| ≤ 1) :
    |(ws.map fun w => t - w).prod| ≤ 1 := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    have h1 : |t - w| ≤ 1 := h w (by simp)
    have h2 := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    calc |t - w| * |(ws.map fun w => t - w).prod| ≤ 1 * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

open Classical in
/-- A priori bound for the fast terms with some slow nodes eliminated. -/
lemma abs_nsum_fast_le (d x : ι → ℝ) (ws : List ℝ) (hws : ∀ w ∈ ws, 3 / 4 ≤ w ∧ w ≤ 1)
    (hx : ∀ j, x j ≤ 1 / 4 → 0 ≤ x j) (a : ℕ) :
    |nsum (fun j => if x j ≤ 1 / 4 then d j else 0) x ws a| ≤ (∑ j, |d j|) * (1 / 4) ^ a := by
  unfold nsum
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : x j ≤ 1 / 4
  · have h0 := hx j hj
    have hP : |(ws.map fun w => x j - w).prod| ≤ 1 :=
      abs_prod_map_sub_le_one _ _ fun w hw => by
        have := hws w hw
        rw [abs_le]; constructor <;> linarith
    have hpow : |x j ^ a| ≤ (1 / 4 : ℝ) ^ a := by
      rw [abs_pow, abs_of_nonneg h0]
      exact pow_le_pow_left₀ h0 hj a
    dsimp only
    rw [if_pos hj, abs_mul, abs_mul]
    calc |d j| * |x j ^ a| * |(ws.map fun w => x j - w).prod|
        ≤ |d j| * (1 / 4) ^ a * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) hP (abs_nonneg _)
            (by positivity)
      _ = |d j| * (1 / 4) ^ a := mul_one _
  · dsimp only
    rw [if_neg hj]
    simp only [zero_mul, abs_zero]
    positivity

open Classical in
/-- **Lemma B.2**, with the fast and the slow nodes listed. -/
theorem fast_part_decay_lists (d x : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (zs ys : List ℝ)
    (hz : ∀ z ∈ zs, 0 ≤ z ∧ z ≤ 1 / 4) (hy : ∀ y ∈ ys, 3 / 4 ≤ y ∧ y ≤ 1)
    (hmem : ∀ j, x j ∈ zs ∨ x j ∈ ys)
    (hF : ∀ l < zs.length + ys.length, |∑ j, d j * x j ^ l| ≤ B) (m : ℕ) :
    |∑ j, (if x j ≤ 1 / 4 then d j else 0) * x j ^ m| ≤
      B * 24 ^ (zs.length + ys.length) * (1 / 3) ^ m := by
  -- Step A: all slow nodes eliminated
  have hA : ∀ a < zs.length, |nsum d x ys a| ≤ 2 ^ ys.length * B := by
    intro a ha
    have h := abs_nsum_append_le d x (c := 1) (B := B) zero_le_one [] (zs.length + ys.length)
      (fun a ha => by rw [nsum_nil]; exact hF a ha) ys
      (fun w hw => by
        have := hy w hw
        rw [abs_le]; constructor <;> linarith) a (by omega)
    rw [List.append_nil] at h
    norm_num at h
    exact h
  -- Step B: the fast nodes put back one at a time
  set B0 : ℝ := (1 + 1 / 4) ^ zs.length * (2 ^ ys.length * B) with hB0
  have hB0nn : 0 ≤ B0 := by positivity
  have hBstep : ∀ k, k ≤ zs.length → ∀ a,
      |nsum d x (zs.drop k ++ ys) a| ≤ 12 ^ k * B0 * (1 / 3) ^ a := by
    intro k
    induction k with
    | zero =>
      intro _ a
      have h0 : nsum d x (zs.drop 0 ++ ys) a = 0 := by
        unfold nsum
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : x j ∈ zs.drop 0 ++ ys := by
          rw [List.drop_zero, List.mem_append]; exact hmem j
        rw [List.prod_eq_zero (List.mem_map.2 ⟨x j, hj, sub_self _⟩), mul_zero]
      rw [h0, abs_zero]
      positivity
    | succ k ih =>
      intro hk a
      have hk' : k < zs.length := hk
      have hdrop : zs.drop k = zs[k] :: zs.drop (k + 1) := List.drop_eq_getElem_cons hk'
      have hzk := hz zs[k] (List.getElem_mem hk')
      have hrec : ∀ a, nsum d x (zs.drop k ++ ys) a =
          nsum d x (zs.drop (k + 1) ++ ys) (a + 1) - zs[k] * nsum d x (zs.drop (k + 1) ++ ys) a := by
        intro a
        rw [hdrop, List.cons_append, nsum_cons]
      have h0 : |nsum d x (zs.drop (k + 1) ++ ys) 0| ≤ 12 * (12 ^ k * B0) := by
        have h1 := abs_nsum_append_le d x (c := 1 / 4) (B := 2 ^ ys.length * B) (by norm_num) ys
          zs.length hA (zs.drop (k + 1))
          (fun w hw => by
            have := hz w (List.mem_of_mem_drop hw)
            rw [abs_le]; constructor <;> linarith) 0
          (by rw [List.length_drop]; omega)
        have h2 : (1 + 1 / 4 : ℝ) ^ (zs.drop (k + 1)).length ≤ (1 + 1 / 4) ^ zs.length :=
          pow_le_pow_right₀ (by norm_num) (by rw [List.length_drop]; omega)
        have h3 : (1 + 1 / 4 : ℝ) ^ (zs.drop (k + 1)).length * (2 ^ ys.length * B) ≤ B0 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        have h4 : (1 : ℝ) ≤ 12 * 12 ^ k := by
          have : (1 : ℝ) ≤ 12 ^ k := one_le_pow₀ (by norm_num)
          linarith
        calc |nsum d x (zs.drop (k + 1) ++ ys) 0| ≤ B0 := h1.trans h3
          _ = 1 * B0 := (one_mul _).symm
          _ ≤ 12 * 12 ^ k * B0 := mul_le_mul_of_nonneg_right h4 hB0nn
          _ = 12 * (12 ^ k * B0) := by ring
      have h5 := decay_step hzk.1 hzk.2 hrec (ih (by omega)) h0 a
      calc |nsum d x (zs.drop (k + 1) ++ ys) a| ≤ 12 * (12 ^ k * B0) * (1 / 3) ^ a := h5
        _ = 12 ^ (k + 1) * B0 * (1 / 3) ^ a := by ring
  have hB' : ∀ a, |nsum d x ys a| ≤ 12 ^ zs.length * B0 * (1 / 3) ^ a := by
    intro a
    have h := hBstep zs.length le_rfl a
    rwa [List.drop_length, List.nil_append] at h
  -- Step C: the sum over the fast terms, with the slow nodes eliminated, is the same sum
  set df : ι → ℝ := fun j => if x j ≤ 1 / 4 then d j else 0 with hdf
  have hfast_nonneg : ∀ j, x j ≤ 1 / 4 → 0 ≤ x j := by
    intro j hj
    rcases hmem j with h | h
    · exact (hz _ h).1
    · have := (hy _ h).1; linarith
  have hC : ∀ a, nsum df x ys a = nsum d x ys a := by
    intro a
    unfold nsum
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : x j ≤ 1 / 4
    · have hdj : df j = d j := if_pos hj
      rw [hdj]
    · have hjy : x j ∈ ys := by
        rcases hmem j with h | h
        · exact absurd (hz _ h).2 hj
        · exact h
      rw [List.prod_eq_zero (List.mem_map.2 ⟨x j, hjy, sub_self _⟩), mul_zero, mul_zero]
  -- Step D: the slow nodes put back one at a time
  set C0 : ℝ := 12 ^ zs.length * B0 with hC0
  have hC0nn : 0 ≤ C0 := by positivity
  have hDstep : ∀ k, k ≤ ys.length → ∀ a,
      |nsum df x (ys.drop k) a| ≤ (12 / 5) ^ k * C0 * (1 / 3) ^ a := by
    intro k
    induction k with
    | zero =>
      intro _ a
      rw [List.drop_zero, hC a, pow_zero, one_mul]
      exact hB' a
    | succ k ih =>
      intro hk a
      have hk' : k < ys.length := hk
      have hdrop : ys.drop k = ys[k] :: ys.drop (k + 1) := List.drop_eq_getElem_cons hk'
      have hyk := hy ys[k] (List.getElem_mem hk')
      have hrec : ∀ a, nsum df x (ys.drop k) a =
          nsum df x (ys.drop (k + 1)) (a + 1) - ys[k] * nsum df x (ys.drop (k + 1)) a := by
        intro a
        rw [hdrop, nsum_cons]
      have hu : ∀ a, |nsum df x (ys.drop (k + 1)) a| ≤ (∑ j, |d j|) * (1 / 4) ^ a := fun a =>
        abs_nsum_fast_le d x _ (fun w hw => hy w (List.mem_of_mem_drop hw)) hfast_nonneg a
      have h5 := unelim_step hyk.1 (by positivity : 0 ≤ (12 / 5 : ℝ) ^ k * C0)
        (Finset.sum_nonneg fun j _ => abs_nonneg (d j)) hrec (ih (by omega)) hu a
      calc |nsum df x (ys.drop (k + 1)) a| ≤ 12 / 5 * ((12 / 5) ^ k * C0) * (1 / 3) ^ a := h5
        _ = (12 / 5) ^ (k + 1) * C0 * (1 / 3) ^ a := by ring
  have hfin := hDstep ys.length le_rfl m
  rw [List.drop_length, nsum_nil] at hfin
  -- the constant
  have hconst : (12 / 5 : ℝ) ^ ys.length * C0 ≤ B * 24 ^ (zs.length + ys.length) := by
    have e : (12 / 5 : ℝ) ^ ys.length * C0 =
        B * ((24 / 5 : ℝ) ^ ys.length * (15 : ℝ) ^ zs.length) := by
      rw [hC0, hB0, show (24 / 5 : ℝ) = 12 / 5 * 2 by norm_num,
        show (15 : ℝ) = 12 * (1 + 1 / 4) by norm_num, mul_pow, mul_pow]
      ring
    rw [e, pow_add]
    have h1 : (24 / 5 : ℝ) ^ ys.length ≤ 24 ^ ys.length :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (15 : ℝ) ^ zs.length ≤ 24 ^ zs.length :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3 : (24 / 5 : ℝ) ^ ys.length * (15 : ℝ) ^ zs.length ≤
        (24 : ℝ) ^ zs.length * 24 ^ ys.length := by
      rw [mul_comm ((24 : ℝ) ^ zs.length)]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left h3 hB
  calc |∑ j, (if x j ≤ 1 / 4 then d j else 0) * x j ^ m|
      ≤ (12 / 5) ^ ys.length * C0 * (1 / 3) ^ m := hfin
    _ ≤ B * 24 ^ (zs.length + ys.length) * (1 / 3) ^ m :=
        mul_le_mul_of_nonneg_right hconst (by positivity)

open Classical in
/-- **Lemma B.2** (Zhou–Suzuki, p. 93), for `Q` terms indexed by `Fin Q`. -/
theorem fast_part_decay {Q : ℕ} (d x : Fin Q → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ j, (0 ≤ x j ∧ x j ≤ 1 / 4) ∨ (3 / 4 ≤ x j ∧ x j ≤ 1))
    (hF : ∀ l < Q, |∑ j, d j * x j ^ l| ≤ B) (m : ℕ) :
    |∑ j, (if x j ≤ 1 / 4 then d j else 0) * x j ^ m| ≤ B * 24 ^ Q * (1 / 3) ^ m := by
  set L : List ℝ := List.ofFn x with hL
  set zs : List ℝ := L.filter fun t => decide (t ≤ 1 / 4) with hzs
  set ys : List ℝ := L.filter fun t => !decide (t ≤ 1 / 4) with hys
  have hlen : zs.length + ys.length = Q := by
    have h := L.length_eq_length_filter_add fun t => decide (t ≤ 1 / 4)
    rw [hL, List.length_ofFn] at h
    rw [hzs, hys, hL]
    exact h.symm
  have hmemL : ∀ j, x j ∈ L := fun j => by
    rw [hL, List.mem_ofFn]; exact ⟨j, rfl⟩
  have hLmem : ∀ t ∈ L, ∃ j, x j = t := fun t ht => by
    rw [hL, List.mem_ofFn] at ht; exact ht
  have hz : ∀ z ∈ zs, 0 ≤ z ∧ z ≤ 1 / 4 := by
    intro z hzmem
    rw [hzs, List.mem_filter] at hzmem
    obtain ⟨j, rfl⟩ := hLmem z hzmem.1
    have hle : x j ≤ 1 / 4 := by simpa using hzmem.2
    rcases hx j with h | h
    · exact h
    · linarith [h.1]
  have hy : ∀ y ∈ ys, 3 / 4 ≤ y ∧ y ≤ 1 := by
    intro y hymem
    rw [hys, List.mem_filter] at hymem
    obtain ⟨j, rfl⟩ := hLmem y hymem.1
    have hnle : ¬ x j ≤ 1 / 4 := by simpa using hymem.2
    rcases hx j with h | h
    · exact absurd h.2 hnle
    · exact h
  have hmem : ∀ j, x j ∈ zs ∨ x j ∈ ys := by
    intro j
    by_cases hj : x j ≤ 1 / 4
    · left; rw [hzs, List.mem_filter]; exact ⟨hmemL j, by simpa using hj⟩
    · right; rw [hys, List.mem_filter]; exact ⟨hmemL j, by simpa using hj⟩
  have h := fast_part_decay_lists d x hB zs ys hz hy hmem (by rw [hlen]; exact hF) m
  rwa [hlen] at h

end

end SampQueryLB.Dev.RateWindow

end

-- ==================== P2M.SampQueryLB.RateWindow.LemmaB2 ====================

section

/-!
# Lemma B.2, with the fast part written as a sum over the fast nodes

Zhou, Suzuki, arXiv:2611.05813, Lemma B.2 (p. 93), in the notation of the source:
`H_m = Σ_{x_j ≤ 1/4} d_j x_j^m`. The statement is `fast_part_decay` of
`P2M.SampQueryLB.RateWindow.FastPart`, where the fast part is written with an indicator.
-/

namespace SampQueryLB.Dev.RateWindow

/-- **Lemma B.2** (Zhou–Suzuki, p. 93): decay of the fast part from bounded samples. -/
theorem lemma_B_2_main {Q : ℕ} (d x : Fin Q → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ j, (0 ≤ x j ∧ x j ≤ 1 / 4) ∨ (3 / 4 ≤ x j ∧ x j ≤ 1))
    (hF : ∀ l : ℕ, l < Q → |∑ j, d j * x j ^ l| ≤ B) (m : ℕ) :
    |∑ j ∈ Finset.univ.filter (fun j => x j ≤ 1 / 4), d j * x j ^ m| ≤
      B * 24 ^ Q * (1 / 3) ^ m := by
  have h := fast_part_decay d x hB hx hF m
  have e : ∑ j ∈ Finset.univ.filter (fun j => x j ≤ 1 / 4), d j * x j ^ m =
      ∑ j, (if x j ≤ 1 / 4 then d j else 0) * x j ^ m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : x j ≤ 1 / 4
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, zero_mul]
  rw [e]
  convert h

end SampQueryLB.Dev.RateWindow

end

-- ==================== the statement ====================

section


theorem solution {Q : ℕ} (d x : Fin Q → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ j, (0 ≤ x j ∧ x j ≤ 1 / 4) ∨ (3 / 4 ≤ x j ∧ x j ≤ 1))
    (hF : ∀ l : ℕ, l < Q → |∑ j, d j * x j ^ l| ≤ B) (m : ℕ) :
    |∑ j ∈ Finset.univ.filter (fun j => x j ≤ 1 / 4), d j * x j ^ m| ≤
      B * 24 ^ Q * (1 / 3) ^ m :=
  SampQueryLB.Dev.RateWindow.lemma_B_2_main d x B hB hx hF m

end
