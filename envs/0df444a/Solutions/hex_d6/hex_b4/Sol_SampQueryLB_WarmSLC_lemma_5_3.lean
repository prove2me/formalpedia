-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-27T17:45:07.697865+00:00
-- url     : https://prove2.me/submissions/616cab2a-1d63-4673-9bde-04fb8b1e0dbf

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Theorems.hex_82.hex_51.Thm_SampQueryLB_WarmSLC_borwein_erdelyi_endpoint

/-!
This file is assembled from the modules
  P2M.SampQueryLB.RateWindow.FastPart
  P2M.SampQueryLB.RateWindow.SlowPart
  P2M.SampQueryLB.RateWindow.Core
  P2M.SampQueryLB.RateWindow.Main
  P2M.SampQueryLB.Lemma53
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

-- ==================== P2M.SampQueryLB.RateWindow.SlowPart ====================

section

/-!
# A derivative bound for exponential sums with slow rates (Lemma B.3)

Zhou, Suzuki, arXiv:2611.05813, Lemma B.3 (p. 94): for `E(x) = Σ_j d_j e^{-s_j x}` with `q` terms
and rates `0 ≤ s_j ≤ a`, on every interval `I = [u, u + D]`,
`‖E′‖_I ≤ (4 e^{aD} q² / D + a) ‖E‖_I`.

The input is the endpoint inequality of Borwein and Erdélyi (the imported statement
`SampQueryLB.WarmSLC.borwein_erdelyi_endpoint`), applied on the left half of `I` to
`t ↦ e^{a(t−x)} E(t)` on `[x, u + D]` and on the right half to `t ↦ E(x − t)` on `[0, x − u]`;
both have nonnegative exponents.
-/

namespace SampQueryLB.Dev.RateWindow

open SampQueryLB.WarmSLC

noncomputable section

/-- The derivative of an exponential sum. -/
lemma hasDerivAt_expSum {r : ℕ} (b₀ : ℝ) (b l : Fin r → ℝ) (t : ℝ) :
    HasDerivAt (fun t => b₀ + ∑ j, b j * Real.exp (l j * t))
      (∑ j, b j * (l j * Real.exp (l j * t))) t := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      HasDerivAt (fun t => b j * Real.exp (l j * t)) (b j * (l j * Real.exp (l j * t))) t := by
    intro j _
    have h1 : HasDerivAt (fun t : ℝ => l j * t) (l j) t := by
      simpa using (hasDerivAt_id t).const_mul (l j)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (l j * t)) (Real.exp (l j * t) * l j) t :=
      (Real.hasDerivAt_exp (l j * t)).comp t h1
    have h3 := h2.const_mul (b j)
    have e : b j * (l j * Real.exp (l j * t)) = b j * (Real.exp (l j * t) * l j) := by ring
    rw [e]
    exact h3
  exact (HasDerivAt.fun_sum h).const_add b₀

/-- The exponential sum `E(t) = Σ_j d_j e^{-s_j t}`. -/
def expSum {q : ℕ} (d s : Fin q → ℝ) (t : ℝ) : ℝ := ∑ j, d j * Real.exp (-(s j * t))

/-- Its derivative `E′(t) = Σ_j d_j (−s_j) e^{-s_j t}`. -/
def expSumDeriv {q : ℕ} (d s : Fin q → ℝ) (t : ℝ) : ℝ :=
  ∑ j, d j * (-(s j) * Real.exp (-(s j * t)))

lemma hasDerivAt_expSum' {q : ℕ} (d s : Fin q → ℝ) (t : ℝ) :
    HasDerivAt (expSum d s) (expSumDeriv d s t) t := by
  have h := hasDerivAt_expSum 0 d (fun j => -(s j)) t
  have e1 : (fun t => (0 : ℝ) + ∑ j, d j * Real.exp (-(s j) * t)) = expSum d s := by
    funext t
    unfold expSum
    rw [zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_mul (s j) t]
  have e2 : ∑ j, d j * (-(s j) * Real.exp (-(s j) * t)) = expSumDeriv d s t := by
    unfold expSumDeriv
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_mul (s j) t]
  rw [e1, e2] at h
  exact h

/-- **Lemma B.3.** -/
theorem slow_deriv_bound {q : ℕ} (d s : Fin q → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ a) {u D M : ℝ} (hD : 0 < D)
    (hM : ∀ t ∈ Set.Icc u (u + D), |expSum d s t| ≤ M) :
    ∀ x ∈ Set.Icc u (u + D),
      |expSumDeriv d s x| ≤ (4 * Real.exp (a * D) * (q : ℝ) ^ 2 / D + a) * M := by
  intro x hx
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM u ⟨le_rfl, by linarith⟩)
  have hexp1 : 1 ≤ Real.exp (a * D) := Real.one_le_exp (by positivity)
  have hq2 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
  rcases le_total x (u + D / 2) with hxl | hxr
  · -- the left half: `g(t) = e^{a (t − x)} E(t)` on `[x, u + D]`
    set g : ℝ → ℝ := fun t => 0 + ∑ j, (d j * Real.exp (-(a * x))) * Real.exp ((a - s j) * t)
      with hg
    have hgE : ∀ t, g t = Real.exp (a * (t - x)) * expSum d s t := by
      intro t
      simp only [hg, zero_add, expSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : Real.exp (-(a * x)) * Real.exp ((a - s j) * t) =
          Real.exp (a * (t - x)) * Real.exp (-(s j * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc d j * Real.exp (-(a * x)) * Real.exp ((a - s j) * t)
          = d j * (Real.exp (-(a * x)) * Real.exp ((a - s j) * t)) := by ring
        _ = d j * (Real.exp (a * (t - x)) * Real.exp (-(s j * t))) := by rw [e]
        _ = Real.exp (a * (t - x)) * (d j * Real.exp (-(s j * t))) := by ring
    have hβ : x < u + D := by linarith
    have hbound : ∀ t ∈ Set.Icc x (u + D), |g t| ≤ Real.exp (a * D) * M := by
      intro t ht
      rw [hgE t, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (a * (t - x)) ≤ Real.exp (a * D) := by
        apply Real.exp_le_exp.2
        have : t - x ≤ D := by linarith [ht.2, hx.1]
        exact mul_le_mul_of_nonneg_left this ha
      exact mul_le_mul h1 (hM t ⟨le_trans hx.1 ht.1, ht.2⟩) (abs_nonneg _) (Real.exp_pos _).le
    have hBE := borwein_erdelyi_endpoint 0 (fun j => d j * Real.exp (-(a * x)))
      (fun j => a - s j) (fun j => by linarith [(hs j).2]) g (fun t => rfl) x (u + D) hβ
      (Real.exp (a * D) * M) hbound
    have hderiv : deriv g x = a * expSum d s x + expSumDeriv d s x := by
      have h := (hasDerivAt_expSum 0 (fun j => d j * Real.exp (-(a * x))) (fun j => a - s j) x).deriv
      rw [h]
      unfold expSum expSumDeriv
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : Real.exp (-(a * x)) * Real.exp ((a - s j) * x) = Real.exp (-(s j * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc d j * Real.exp (-(a * x)) * ((a - s j) * Real.exp ((a - s j) * x))
          = d j * (a - s j) * (Real.exp (-(a * x)) * Real.exp ((a - s j) * x)) := by ring
        _ = d j * (a - s j) * Real.exp (-(s j * x)) := by rw [e]
        _ = a * (d j * Real.exp (-(s j * x))) + d j * (-(s j) * Real.exp (-(s j * x))) := by ring
    have hlen : D / 2 ≤ u + D - x := by linarith
    have h1 : 2 * (q : ℝ) ^ 2 / (u + D - x) ≤ 4 * (q : ℝ) ^ 2 / D := by
      rw [div_le_div_iff₀ (by linarith) hD]
      nlinarith
    have h2 : |deriv g x| ≤ 4 * (q : ℝ) ^ 2 / D * (Real.exp (a * D) * M) :=
      hBE.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    have h3 : |expSumDeriv d s x| ≤ |deriv g x| + a * |expSum d s x| := by
      have e : expSumDeriv d s x = deriv g x - a * expSum d s x := by rw [hderiv]; ring
      rw [e]
      calc |deriv g x - a * expSum d s x| ≤ |deriv g x| + |a * expSum d s x| := abs_sub _ _
        _ = |deriv g x| + a * |expSum d s x| := by rw [abs_mul, abs_of_nonneg ha]
    have h4 : a * |expSum d s x| ≤ a * M := mul_le_mul_of_nonneg_left (hM x hx) ha
    calc |expSumDeriv d s x| ≤ |deriv g x| + a * |expSum d s x| := h3
      _ ≤ 4 * (q : ℝ) ^ 2 / D * (Real.exp (a * D) * M) + a * M := add_le_add h2 h4
      _ = (4 * Real.exp (a * D) * (q : ℝ) ^ 2 / D + a) * M := by ring
  · -- the right half: `h(t) = E(x − t)` on `[0, x − u]`
    set h : ℝ → ℝ := fun t => 0 + ∑ j, (d j * Real.exp (-(s j * x))) * Real.exp (s j * t)
      with hh
    have hhE : ∀ t, h t = expSum d s (x - t) := by
      intro t
      simp only [hh, zero_add, expSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hβ : (0 : ℝ) < x - u := by linarith
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) (x - u), |h t| ≤ M := by
      intro t ht
      rw [hhE t]
      exact hM (x - t) ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩
    have hBE := borwein_erdelyi_endpoint 0 (fun j => d j * Real.exp (-(s j * x)))
      (fun j => s j) (fun j => (hs j).1) h (fun t => rfl) 0 (x - u) hβ M hbound
    have hderiv : deriv h 0 = -expSumDeriv d s x := by
      have h' := (hasDerivAt_expSum 0 (fun j => d j * Real.exp (-(s j * x))) (fun j => s j) 0).deriv
      rw [h']
      unfold expSumDeriv
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_zero, Real.exp_zero]
      ring
    have hlen : D / 2 ≤ x - u - 0 := by linarith
    have h1 : 2 * (q : ℝ) ^ 2 / (x - u - 0) ≤ 4 * (q : ℝ) ^ 2 / D := by
      rw [div_le_div_iff₀ (by linarith) hD]
      nlinarith
    have h2 : |expSumDeriv d s x| ≤ 4 * (q : ℝ) ^ 2 / D * M := by
      have e : |expSumDeriv d s x| = |deriv h 0| := by rw [hderiv, abs_neg]
      rw [e]
      exact hBE.trans (mul_le_mul_of_nonneg_right h1 hM0)
    have h3 : 4 * (q : ℝ) ^ 2 / D * M ≤ (4 * Real.exp (a * D) * (q : ℝ) ^ 2 / D + a) * M := by
      apply mul_le_mul_of_nonneg_right _ hM0
      have h4 : 4 * (q : ℝ) ^ 2 / D ≤ 4 * Real.exp (a * D) * (q : ℝ) ^ 2 / D := by
        apply div_le_div_of_nonneg_right _ hD.le
        nlinarith
      linarith
    exact h2.trans h3

end

end SampQueryLB.Dev.RateWindow

end

-- ==================== P2M.SampQueryLB.RateWindow.Core ====================

section

/-!
# The analytic core of the rate window lemma

Zhou, Suzuki, arXiv:2611.05813, Appendix B.2 (pp. 97–98), the last part of the proof of
Lemma B.1. A differentiable function `L` cannot at the same time

* follow `1/p` within the factors `0.89` and `1.11` on the points `p_m = p_b + m Δ`,
  `m₀ ≤ m ≤ m₁`, of a grid with `p₀ ≤ p_{m₀} ≤ 1.01 p₀`, `Δ ≤ p₀/100` and
  `2 p_{m₀} + Δ ≤ p_{m₁}`, and
* satisfy a Markov-type bound `‖L′‖_I ≤ κ ‖L‖_I` on `I = [p_{m₀}, p_{m₁}]` with `κ ≤ 1/(1000 p₀)`.

Indeed the second property and the grid values give `‖L‖_I ≤ 2/p₀` and `‖L′‖_I ≤ 0.002/p₀²`,
while `L` must drop by `0.335/p_{m₀}` between `p_{m₀}` and the first grid point beyond `2 p_{m₀}`.
-/

namespace SampQueryLB.Dev.RateWindow

theorem slow_part_contradiction (L L' : ℝ → ℝ) (hL : ∀ x, HasDerivAt L (L' x) x)
    {p0 pb Δ κ : ℝ} (m0 m1 : ℕ) (hp0 : 0 < p0) (hΔ : 0 < Δ) (hΔ' : Δ ≤ p0 / 100)
    (hlo : p0 ≤ pb + m0 * Δ) (hhi : pb + m0 * Δ ≤ 101 / 100 * p0)
    (hlong : 2 * (pb + m0 * Δ) + Δ ≤ pb + m1 * Δ)
    (hgrid : ∀ m : ℕ, m0 ≤ m → m ≤ m1 →
      89 / 100 / (pb + m * Δ) ≤ L (pb + m * Δ) ∧ L (pb + m * Δ) ≤ 111 / 100 / (pb + m * Δ))
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (1000 * p0))
    (hmarkov : ∀ N : ℝ, (∀ x ∈ Set.Icc (pb + m0 * Δ) (pb + m1 * Δ), |L x| ≤ N) →
      ∀ x ∈ Set.Icc (pb + m0 * Δ) (pb + m1 * Δ), |L' x| ≤ κ * N) : False := by
  obtain ⟨g0, hg0⟩ : ∃ g0 : ℝ, g0 = pb + m0 * Δ := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℝ, g1 = pb + m1 * Δ := ⟨_, rfl⟩
  rw [← hg0] at hlo hhi hlong hmarkov
  rw [← hg1] at hlong hmarkov
  have hg0pos : 0 < g0 := lt_of_lt_of_le hp0 hlo
  have hg01 : g0 ≤ g1 := by linarith
  have hgm : ∀ m : ℕ, m0 ≤ m → g0 ≤ pb + m * Δ := by
    intro m hm
    have h : (m0 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_right h hΔ.le
    rw [hg0]
    linarith
  have hgm1 : ∀ m : ℕ, m ≤ m1 → pb + m * Δ ≤ g1 := by
    intro m hm
    have h : (m : ℝ) ≤ m1 := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_right h hΔ.le
    rw [hg1]
    linarith
  have hdiff : ∀ x, DifferentiableAt ℝ L x := fun x => (hL x).differentiableAt
  have hderiv : ∀ x, deriv L x = L' x := fun x => (hL x).deriv
  have hcont : Continuous L := continuous_iff_continuousAt.2 fun x => (hL x).continuousAt
  -- the maximum of `|L|` on `I`
  obtain ⟨xs, hxs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hg01)
    (hcont.abs.continuousOn (s := Set.Icc g0 g1))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = |L xs| := ⟨_, rfl⟩
  have hNle : ∀ x ∈ Set.Icc g0 g1, |L x| ≤ N := fun x hx => by
    rw [hN]; exact isMaxOn_iff.1 hmax x hx
  have hN0 : 0 ≤ N := by rw [hN]; exact abs_nonneg _
  have hd : ∀ x ∈ Set.Icc g0 g1, |L' x| ≤ κ * N := hmarkov N hNle
  have hmvt : ∀ x ∈ Set.Icc g0 g1, ∀ y ∈ Set.Icc g0 g1, |L y - L x| ≤ κ * N * |y - x| := by
    intro x hx y hy
    have h := (convex_Icc g0 g1).norm_image_sub_le_of_norm_deriv_le (f := L) (C := κ * N)
      (fun z _ => hdiff z) (fun z hz => by rw [hderiv z, Real.norm_eq_abs]; exact hd z hz) hx hy
    simpa [Real.norm_eq_abs] using h
  -- a grid point at distance at most `Δ` to the left of the maximizer
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(xs - g0) / Δ⌋₊ := ⟨_, rfl⟩
  have hquot0 : 0 ≤ (xs - g0) / Δ := div_nonneg (by linarith [hxs.1]) hΔ.le
  have hk1 : (k : ℝ) * Δ ≤ xs - g0 := by
    have := Nat.floor_le hquot0
    rw [← hk] at this
    rwa [le_div_iff₀ hΔ] at this
  have hk2 : xs - g0 < ((k : ℝ) + 1) * Δ := by
    have := Nat.lt_floor_add_one ((xs - g0) / Δ)
    rw [← hk] at this
    rwa [div_lt_iff₀ hΔ] at this
  have hkm : m0 + k ≤ m1 := by
    by_contra hcon
    have h1 : m1 + 1 ≤ m0 + k := by omega
    have h2 : ((m1 : ℝ) + 1) ≤ (m0 : ℝ) + k := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right h2 hΔ.le
    have h4 := hxs.2
    rw [hg1] at h4
    rw [hg0] at hk1
    linarith
  have hpk : pb + ((m0 + k : ℕ) : ℝ) * Δ = g0 + k * Δ := by rw [hg0]; push_cast; ring
  have hgk := hgrid (m0 + k) (by omega) hkm
  rw [hpk] at hgk
  have hgk_mem : g0 + k * Δ ∈ Set.Icc g0 g1 := by
    constructor
    · have : 0 ≤ (k : ℝ) * Δ := by positivity
      linarith
    · have := hgm1 (m0 + k) hkm
      rw [hpk] at this
      exact this
  have hgk_ge : p0 ≤ g0 + k * Δ := by
    have : 0 ≤ (k : ℝ) * Δ := by positivity
    linarith
  have hgk_pos : 0 < g0 + k * Δ := lt_of_lt_of_le hp0 hgk_ge
  have hLgk : |L (g0 + k * Δ)| ≤ 111 / 100 / p0 := by
    have h1 : 0 ≤ L (g0 + k * Δ) := le_trans (by positivity) hgk.1
    rw [abs_of_nonneg h1]
    exact hgk.2.trans (div_le_div_of_nonneg_left (by norm_num) hp0 hgk_ge)
  have hκΔ : κ * Δ ≤ 1 / 100000 := by
    have h1 : κ * Δ ≤ 1 / (1000 * p0) * (p0 / 100) := mul_le_mul hκ hΔ' hΔ.le (by positivity)
    have h2 : 1 / (1000 * p0) * (p0 / 100) = 1 / 100000 := by
      field_simp
      norm_num
    linarith
  have hNbound : N ≤ 2 / p0 := by
    have h1 := hmvt (g0 + k * Δ) hgk_mem xs hxs
    have h2 : |xs - (g0 + k * Δ)| ≤ Δ := by
      rw [abs_le]; constructor <;> linarith
    have h3 : κ * N * |xs - (g0 + k * Δ)| ≤ N / 100000 := by
      calc κ * N * |xs - (g0 + k * Δ)| ≤ κ * N * Δ :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ0 hN0)
        _ = κ * Δ * N := by ring
        _ ≤ 1 / 100000 * N := mul_le_mul_of_nonneg_right hκΔ hN0
        _ = N / 100000 := by ring
    have h4 : N ≤ |L (g0 + k * Δ)| + |L xs - L (g0 + k * Δ)| := by
      rw [hN]
      have := abs_add_le (L (g0 + k * Δ)) (L xs - L (g0 + k * Δ))
      rwa [add_sub_cancel] at this
    have h5 : (0 : ℝ) < 1 / p0 := by positivity
    have h6 : 111 / 100 / p0 = 111 / 100 * (1 / p0) := by ring
    have h7 : 2 / p0 = 2 * (1 / p0) := by ring
    rw [h7]
    linarith
  -- the drop between `p_{m₀}` and the first grid point beyond `2 p_{m₀}`
  obtain ⟨k2, hk2def⟩ : ∃ k2 : ℕ, k2 = ⌈g0 / Δ⌉₊ := ⟨_, rfl⟩
  have hk2a : g0 ≤ (k2 : ℝ) * Δ := by
    have := Nat.le_ceil (g0 / Δ)
    rw [← hk2def] at this
    rwa [div_le_iff₀ hΔ] at this
  have hk2b : (k2 : ℝ) * Δ < g0 + Δ := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg hg0pos.le hΔ.le)
    rw [← hk2def] at h1
    have h2 : (g0 / Δ + 1) * Δ = g0 + Δ := by
      rw [add_mul, div_mul_cancel₀ _ hΔ.ne', one_mul]
    calc (k2 : ℝ) * Δ < (g0 / Δ + 1) * Δ := mul_lt_mul_of_pos_right h1 hΔ
      _ = g0 + Δ := h2
  have hk2m : m0 + k2 ≤ m1 := by
    by_contra hcon
    have h1 : m1 + 1 ≤ m0 + k2 := by omega
    have h2 : ((m1 : ℝ) + 1) ≤ (m0 : ℝ) + k2 := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right h2 hΔ.le
    have h4 := hlong
    rw [hg1] at h4
    have h5 := hk2b
    have h6 := hg0
    linarith
  have hpk2 : pb + ((m0 + k2 : ℕ) : ℝ) * Δ = g0 + k2 * Δ := by rw [hg0]; push_cast; ring
  have hg2 := hgrid (m0 + k2) (by omega) hk2m
  rw [hpk2] at hg2
  have hg0grid := hgrid m0 le_rfl (by omega)
  rw [← hg0] at hg0grid
  have hg2_mem : g0 + k2 * Δ ∈ Set.Icc g0 g1 := by
    constructor
    · linarith
    · have := hgm1 (m0 + k2) hk2m
      rw [hpk2] at this
      exact this
  have hg0_mem : g0 ∈ Set.Icc g0 g1 := ⟨le_rfl, hg01⟩
  have hdrop_lower : 67 / 200 / g0 ≤ L g0 - L (g0 + k2 * Δ) := by
    have h1 : 111 / 100 / (g0 + k2 * Δ) ≤ 111 / 100 / (2 * g0) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2 : 89 / 100 / g0 - 111 / 100 / (2 * g0) = 67 / 200 / g0 := by ring
    linarith [hg0grid.1, hg2.2]
  have hdrop_upper : L g0 - L (g0 + k2 * Δ) ≤ κ * N * (g0 + Δ) := by
    have h1 := hmvt g0 hg0_mem (g0 + k2 * Δ) hg2_mem
    have h2 : |g0 + k2 * Δ - g0| ≤ g0 + Δ := by
      rw [abs_le]; constructor <;> linarith
    have h3 : L g0 - L (g0 + k2 * Δ) ≤ |L (g0 + k2 * Δ) - L g0| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact h3.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ0 hN0)))
  -- numbers: `67/200/g0 ≥ 0.33/p0` but `κ N (g0 + Δ) ≤ 0.00204/p0`
  have hA : 33 / 100 * (1 / p0) ≤ 67 / 200 / g0 := by
    have h1 : 67 / 200 / (101 / 100 * p0) ≤ 67 / 200 / g0 :=
      div_le_div_of_nonneg_left (by norm_num) hg0pos hhi
    have h2 : 67 / 200 / (101 / 100 * p0) = 67 / 202 * (1 / p0) := by
      field_simp
      norm_num
    have h3 : (0 : ℝ) < 1 / p0 := by positivity
    have h4 : 33 / 100 * (1 / p0) ≤ 67 / 202 * (1 / p0) :=
      mul_le_mul_of_nonneg_right (by norm_num) h3.le
    linarith
  have hB : κ * N * (g0 + Δ) ≤ 1 / 100 * (1 / p0) := by
    have h1 : κ * N ≤ 1 / (1000 * p0) * (2 / p0) := mul_le_mul hκ hNbound hN0 (by positivity)
    have h2 : g0 + Δ ≤ 102 / 100 * p0 := by linarith
    have h3 : κ * N * (g0 + Δ) ≤ 1 / (1000 * p0) * (2 / p0) * (102 / 100 * p0) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : 1 / (1000 * p0) * (2 / p0) * (102 / 100 * p0) = 204 / 100000 * (1 / p0) := by
      field_simp; norm_num
    have h5 : (0 : ℝ) < 1 / p0 := by positivity
    linarith
  have h5 : (0 : ℝ) < 1 / p0 := by positivity
  linarith

end SampQueryLB.Dev.RateWindow

end

-- ==================== P2M.SampQueryLB.RateWindow.Main ====================

section

/-!
# The rate window lemma (Lemma 5.3 = Lemma B.1)

Zhou, Suzuki, arXiv:2611.05813, Lemma 5.3 (p. 39) and Appendix B.2 (pp. 95–98). If
`f(p) = Σ_j c_j e^{-s_j p}` has `q` terms and `|p f(p) − 1| ≤ 1/10` for `p = 4, 6, …, P`, then for
every `p₀` with `C q ≤ p₀ ≤ c P / q²` some rate with nonzero coefficient lies in
`(c / (q² p₀), C q / p₀)`, where `c = 2^{-20}`, `C = 10240`.

Assume not, and put `a = c/(q² p₀)`, `b = C q / p₀`. After setting the rates of the vanishing
coefficients to `0`, every rate is `≤ a` (slow) or `≥ b` (fast). On the even grid
`p_m = p_b + m Δ`, `p_b = 2⌈p₀/4⌉`, `Δ = 2⌈log 4 / (2b)⌉`, the function is a power sum with nodes
`e^{-s_j Δ} ∈ (0, 1/4] ∪ [3/4, 1]`, so the fast part is negligible beyond `p₀` (Lemma B.2) and the
slow part `L` follows `1/p` within `0.89` and `1.11` on the grid points in `[p_*, P]`. On
`I = [p_*, p_* + D]`, `D = Δ ⌊1/(2aΔ)⌋`, Lemma B.3 gives `‖L′‖_I ≤ (33 c / p₀) ‖L‖_I`, which is
incompatible with these values (`slow_part_contradiction`).
-/

namespace SampQueryLB.Dev.RateWindow

noncomputable section

lemma exp_half_le_two' : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma log_four_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)

lemma log_four_le : Real.log 4 ≤ 7 / 5 := by
  have h1 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_lt_d9
  rw [h1]
  linarith

lemma exp_neg_log_four : Real.exp (-Real.log 4) = 1 / 4 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

set_option maxHeartbeats 1600000 in
/-- **Lemma B.1**: the rate window lemma with the number of terms `q` in the window. -/
theorem rate_window_q (P q : ℕ) (hq : 1 ≤ q)
    (cs ss : Fin q → ℝ) (hs : ∀ j, 0 ≤ ss j)
    (hf : ∀ p : ℕ, 4 ≤ p → p ≤ P → Even p →
      |(p : ℝ) * ∑ j, cs j * Real.exp (-(ss j * p)) - 1| ≤ 1 / 10)
    (p0 : ℝ) (hp0 : 10240 * (q : ℝ) ≤ p0) (hp0' : p0 ≤ (2 : ℝ)⁻¹ ^ 20 * P / (q : ℝ) ^ 2) :
    ∃ j, cs j ≠ 0 ∧ (2 : ℝ)⁻¹ ^ 20 / ((q : ℝ) ^ 2 * p0) < ss j ∧ ss j < 10240 * q / p0 := by
  classical
  by_contra hcon
  push_neg at hcon
  -- constants
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = (2 : ℝ)⁻¹ ^ 20 := ⟨_, rfl⟩
  rw [← hcc] at hp0' hcon
  have hcc0 : 0 < cc := by rw [hcc]; positivity
  have hcc1 : cc ≤ 1 / 1000000 := by rw [hcc]; norm_num
  obtain ⟨qr, hqr⟩ : ∃ qr : ℝ, qr = (q : ℝ) := ⟨_, rfl⟩
  rw [← hqr] at hp0 hp0' hcon
  have hq1 : 1 ≤ qr := by rw [hqr]; exact_mod_cast hq
  have hqsq : 1 ≤ qr ^ 2 := by nlinarith
  have hp0big : 10240 ≤ p0 := by nlinarith
  have hp0pos : 0 < p0 := by linarith
  have hPnn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = cc / (qr ^ 2 * p0) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 10240 * qr / p0 := ⟨_, rfl⟩
  rw [← ha, ← hb] at hcon
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbp : b * p0 = 10240 * qr := by rw [hb]; field_simp
  have haq : a * qr ^ 2 * p0 = cc := by rw [ha]; field_simp
  have hap : a * p0 ≤ cc := by
    have h1 : a * p0 * 1 ≤ a * p0 * qr ^ 2 :=
      mul_le_mul_of_nonneg_left hqsq (by positivity)
    have h2 : a * p0 * qr ^ 2 = cc := by rw [← haq]; ring
    linarith
  have haP : 1 ≤ a * P := by
    have h1 : p0 * qr ^ 2 ≤ cc * P := (le_div_iff₀ (by positivity)).1 hp0'
    have h2 : a * P * (qr ^ 2 * p0) = cc * P := by
      calc a * P * (qr ^ 2 * p0) = a * qr ^ 2 * p0 * P := by ring
        _ = cc * P := by rw [haq]
    have h3 : 0 < qr ^ 2 * p0 := by positivity
    by_contra hlt
    push_neg at hlt
    have h4 : a * P * (qr ^ 2 * p0) < 1 * (qr ^ 2 * p0) := mul_lt_mul_of_pos_right hlt h3
    linarith
  have hp0P : p0 ≤ P := by
    have h1 : a * p0 ≤ a * P := by linarith
    exact le_of_mul_le_mul_left h1 ha0
  -- the rates of the vanishing coefficients are set to zero
  obtain ⟨s', hs'⟩ : ∃ s' : Fin q → ℝ, s' = fun j => if cs j = 0 then 0 else ss j := ⟨_, rfl⟩
  have hs'0 : ∀ j, 0 ≤ s' j := by
    intro j
    rw [hs']
    dsimp only
    split_ifs
    · exact le_rfl
    · exact hs j
  have hterm : ∀ (j : Fin q) (t : ℝ),
      cs j * Real.exp (-(ss j * t)) = cs j * Real.exp (-(s' j * t)) := by
    intro j t
    rw [hs']
    dsimp only
    split_ifs with h
    · rw [h, zero_mul, zero_mul]
    · rfl
  have hdich : ∀ j, s' j ≤ a ∨ b ≤ s' j := by
    intro j
    by_cases h : cs j = 0
    · left
      rw [hs']
      dsimp only
      rw [if_pos h]
      exact ha0.le
    · have hsj : s' j = ss j := by
        rw [hs']
        dsimp only
        rw [if_neg h]
      rw [hsj]
      by_cases h2 : a < ss j
      · right; exact hcon j h h2
      · left; exact not_lt.1 h2
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun t => ∑ j, cs j * Real.exp (-(s' j * t)) := ⟨_, rfl⟩
  have hfN : ∀ p : ℕ, 4 ≤ p → p ≤ P → Even p → |(p : ℝ) * f p - 1| ≤ 1 / 10 := by
    intro p h1 h2 h3
    have h4 := hf p h1 h2 h3
    have h5 : f p = ∑ j, cs j * Real.exp (-(ss j * p)) := by
      rw [hfdef]
      exact Finset.sum_congr rfl fun j _ => (hterm j p).symm
    rw [h5]
    exact h4
  -- the grid
  obtain ⟨kb, hkb⟩ : ∃ kb : ℕ, kb = ⌈p0 / 4⌉₊ := ⟨_, rfl⟩
  obtain ⟨kd, hkd⟩ : ∃ kd : ℕ, kd = ⌈Real.log 4 / (2 * b)⌉₊ := ⟨_, rfl⟩
  have hkb1 : p0 / 4 ≤ kb := by rw [hkb]; exact Nat.le_ceil _
  have hkb2 : (kb : ℝ) < p0 / 4 + 1 := by
    rw [hkb]; exact Nat.ceil_lt_add_one (by positivity)
  have hkd1 : Real.log 4 / (2 * b) ≤ kd := by rw [hkd]; exact Nat.le_ceil _
  have hkd2 : (kd : ℝ) < Real.log 4 / (2 * b) + 1 := by
    rw [hkd]; exact Nat.ceil_lt_add_one (div_nonneg log_four_pos.le (by positivity))
  obtain ⟨pb, hpb⟩ : ∃ pb : ℝ, pb = 2 * (kb : ℝ) := ⟨_, rfl⟩
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = 2 * (kd : ℝ) := ⟨_, rfl⟩
  have hpb1 : p0 / 2 ≤ pb := by rw [hpb]; linarith
  have hpb2 : pb ≤ 3 / 5 * p0 := by rw [hpb]; linarith
  have h2b : (0 : ℝ) < 2 * b := by positivity
  have hbΔ : Real.log 4 ≤ b * Δ := by
    have h1 := (div_le_iff₀ h2b).1 hkd1
    rw [hΔdef]
    linarith
  have hΔ0 : 0 < Δ := by
    by_contra h
    push_neg at h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hb0.le h
    linarith [log_four_pos]
  have hΔb : Δ * b < 7 / 5 + 2 * b := by
    have h1 := mul_lt_mul_of_pos_right hkd2 h2b
    rw [add_mul, div_mul_cancel₀ _ h2b.ne', one_mul] at h1
    rw [hΔdef]
    linarith [log_four_le]
  have hΔq : Δ * (100 * qr) ≤ p0 := by
    have h1 : Δ * (10240 * qr) < 7 / 5 * p0 + 2 * (10240 * qr) := by
      have e : Δ * (10240 * qr) = Δ * b * p0 := by rw [mul_assoc, hbp]
      rw [e]
      calc Δ * b * p0 < (7 / 5 + 2 * b) * p0 := mul_lt_mul_of_pos_right hΔb hp0pos
        _ = 7 / 5 * p0 + 2 * (b * p0) := by ring
        _ = 7 / 5 * p0 + 2 * (10240 * qr) := by rw [hbp]
    linarith
  have hΔ' : Δ ≤ p0 / 100 := by
    have h1 : Δ * (100 * 1) ≤ Δ * (100 * qr) :=
      mul_le_mul_of_nonneg_left (by linarith) hΔ0.le
    linarith
  have haΔ : a * Δ ≤ cc / 100 := by
    have h1 : a * (Δ * (100 * qr)) ≤ a * p0 := mul_le_mul_of_nonneg_left hΔq ha0.le
    have h2 : a * Δ * 100 * 1 ≤ a * Δ * 100 * qr :=
      mul_le_mul_of_nonneg_left hq1 (by positivity)
    have h3 : a * (Δ * (100 * qr)) = a * Δ * 100 * qr := by ring
    linarith
  -- grid points are even integers at least four
  have hgridN : ∀ m : ℕ, pb + m * Δ ≤ P →
      |(pb + m * Δ) * f (pb + m * Δ) - 1| ≤ 1 / 10 := by
    intro m hm
    have hcast : ((2 * kb + m * (2 * kd) : ℕ) : ℝ) = pb + m * Δ := by
      rw [hpb, hΔdef]; push_cast; ring
    have h4 : 4 ≤ 2 * kb + m * (2 * kd) := by
      have h1 : (4 : ℝ) ≤ ((2 * kb : ℕ) : ℝ) := by push_cast; linarith
      have h2 : 4 ≤ 2 * kb := by exact_mod_cast h1
      omega
    have hle : 2 * kb + m * (2 * kd) ≤ P := by
      have h1 : ((2 * kb + m * (2 * kd) : ℕ) : ℝ) ≤ (P : ℝ) := by rw [hcast]; exact hm
      exact_mod_cast h1
    have hev : Even (2 * kb + m * (2 * kd)) := ⟨kb + m * kd, by ring⟩
    have h := hfN _ h4 hle hev
    rwa [hcast] at h
  -- the nodes
  obtain ⟨x, hx⟩ : ∃ x : Fin q → ℝ, x = fun j => Real.exp (-(s' j * Δ)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin q → ℝ, d = fun j => cs j * Real.exp (-(s' j * pb)) := ⟨_, rfl⟩
  have hterm2 : ∀ (j : Fin q) (m : ℕ),
      cs j * Real.exp (-(s' j * (pb + m * Δ))) = d j * x j ^ m := by
    intro j m
    rw [hx, hd]
    dsimp only
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hfgrid : ∀ m : ℕ, f (pb + m * Δ) = ∑ j, d j * x j ^ m := by
    intro m
    rw [hfdef]
    exact Finset.sum_congr rfl fun j _ => hterm2 j m
  have hxpos : ∀ j, 0 < x j := by
    intro j; rw [hx]; exact Real.exp_pos _
  have hx1 : ∀ j, x j ≤ 1 := by
    intro j
    rw [hx]
    dsimp only
    rw [Real.exp_le_one_iff]
    have := mul_nonneg (hs'0 j) hΔ0.le
    linarith
  have hxfast : ∀ j, b ≤ s' j → x j ≤ 1 / 4 := by
    intro j hj
    rw [hx]
    dsimp only
    rw [← exp_neg_log_four]
    apply Real.exp_le_exp.2
    have h1 : b * Δ ≤ s' j * Δ := mul_le_mul_of_nonneg_right hj hΔ0.le
    linarith
  have hxslow : ∀ j, s' j ≤ a → 3 / 4 ≤ x j := by
    intro j hj
    rw [hx]
    dsimp only
    have h1 : s' j * Δ ≤ a * Δ := mul_le_mul_of_nonneg_right hj hΔ0.le
    have h2 := Real.add_one_le_exp (-(s' j * Δ))
    linarith
  have hfast_iff : ∀ j, x j ≤ 1 / 4 ↔ b ≤ s' j := by
    intro j
    constructor
    · intro h
      rcases hdich j with h1 | h1
      · have := hxslow j h1
        linarith
      · exact h1
    · exact hxfast j
  have hxrange : ∀ j, (0 ≤ x j ∧ x j ≤ 1 / 4) ∨ (3 / 4 ≤ x j ∧ x j ≤ 1) := by
    intro j
    rcases hdich j with h1 | h1
    · right; exact ⟨hxslow j h1, hx1 j⟩
    · left; exact ⟨(hxpos j).le, hxfast j h1⟩
  -- the first `q` samples
  have hF : ∀ l < q, |∑ j, d j * x j ^ l| ≤ 11 / 5 / p0 := by
    intro l hl
    rw [← hfgrid l]
    have hlq : (l : ℝ) ≤ qr := by
      rw [hqr]; exact_mod_cast hl.le
    have h1 : (l : ℝ) * Δ ≤ p0 / 100 := by
      have h2 : (l : ℝ) * Δ ≤ qr * Δ := mul_le_mul_of_nonneg_right hlq hΔ0.le
      linarith
    have hl0 : 0 ≤ (l : ℝ) * Δ := by positivity
    have hgP : pb + l * Δ ≤ P := by linarith
    have hgpos : 0 < pb + l * Δ := by linarith
    have h3 := hgridN l hgP
    have h4 : |(pb + l * Δ) * f (pb + l * Δ)| ≤ 11 / 10 := by
      have h5 := abs_sub_abs_le_abs_sub ((pb + l * Δ) * f (pb + l * Δ)) 1
      rw [abs_one] at h5
      linarith
    rw [abs_mul, abs_of_pos hgpos] at h4
    have h6 : p0 / 2 * |f (pb + l * Δ)| ≤ 11 / 10 := by
      have h7 : p0 / 2 * |f (pb + l * Δ)| ≤ (pb + l * Δ) * |f (pb + l * Δ)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    rw [le_div_iff₀ hp0pos]
    linarith
  have hH := fast_part_decay d x (B := 11 / 5 / p0) (by positivity) hxrange hF
  -- the slow part
  obtain ⟨dL, hdL⟩ : ∃ dL : Fin q → ℝ, dL = fun j => if b ≤ s' j then 0 else cs j := ⟨_, rfl⟩
  obtain ⟨sL, hsL⟩ : ∃ sL : Fin q → ℝ, sL = fun j => if b ≤ s' j then 0 else s' j := ⟨_, rfl⟩
  have hsLr : ∀ j, 0 ≤ sL j ∧ sL j ≤ a := by
    intro j
    rw [hsL]
    dsimp only
    split_ifs with h
    · exact ⟨le_rfl, ha0.le⟩
    · rcases hdich j with h1 | h1
      · exact ⟨hs'0 j, h1⟩
      · exact absurd h1 h
  have hLgrid : ∀ m : ℕ, expSum dL sL (pb + m * Δ) =
      f (pb + m * Δ) - ∑ j, (if x j ≤ 1 / 4 then d j else 0) * x j ^ m := by
    intro m
    rw [hfgrid m, ← Finset.sum_sub_distrib]
    unfold expSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdL, hsL]
    dsimp only
    by_cases h : b ≤ s' j
    · rw [if_pos h, if_pos h, if_pos ((hfast_iff j).2 h)]
      ring
    · have h' : ¬ x j ≤ 1 / 4 := fun hh => h ((hfast_iff j).1 hh)
      rw [if_neg h, if_neg h, if_neg h', hterm2 j m]
      ring
  -- the first grid point beyond `p₀`
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, m0 = ⌈(p0 - pb) / Δ⌉₊ := ⟨_, rfl⟩
  have hm0a : p0 ≤ pb + m0 * Δ := by
    have h1 : (p0 - pb) / Δ ≤ m0 := by rw [hm0]; exact Nat.le_ceil _
    have h2 := (div_le_iff₀ hΔ0).1 h1
    linarith
  have hm0b : pb + m0 * Δ < p0 + Δ := by
    have h1 : (m0 : ℝ) < (p0 - pb) / Δ + 1 := by
      rw [hm0]; exact Nat.ceil_lt_add_one (div_nonneg (by linarith) hΔ0.le)
    have h2 := mul_lt_mul_of_pos_right h1 hΔ0
    rw [add_mul, div_mul_cancel₀ _ hΔ0.ne', one_mul] at h2
    linarith
  have hhi : pb + m0 * Δ ≤ 101 / 100 * p0 := by linarith
  have hm08 : 8 * q ≤ m0 := by
    have h1 : 8 * qr * Δ ≤ p0 - pb := by
      have h2 : 8 * qr * Δ = 8 / 100 * (Δ * (100 * qr)) := by ring
      rw [h2]
      linarith
    have h3 : 8 * qr ≤ (p0 - pb) / Δ := by rwa [le_div_iff₀ hΔ0]
    have h4 : (p0 - pb) / Δ ≤ m0 := by rw [hm0]; exact Nat.le_ceil _
    have h5 : ((8 * q : ℕ) : ℝ) ≤ (m0 : ℝ) := by
      push_cast
      rw [← hqr]
      linarith
    exact_mod_cast h5
  have hgm_ge : ∀ m : ℕ, m0 ≤ m → pb + m0 * Δ ≤ pb + m * Δ := by
    intro m hm
    have h1 : (m0 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_right h1 hΔ0.le
    linarith
  have hmono : ∀ m : ℕ, m0 ≤ m →
      (pb + m * Δ) * (1 / 3 : ℝ) ^ m ≤ (pb + m0 * Δ) * (1 / 3 : ℝ) ^ m0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have h1 := hgm_ge m hm
      have h2 : (pb + ((m + 1 : ℕ) : ℝ) * Δ) * (1 / 3 : ℝ) ^ (m + 1) ≤
          (pb + m * Δ) * (1 / 3 : ℝ) ^ m := by
        have h3 : (pb + ((m + 1 : ℕ) : ℝ) * Δ) * (1 / 3 : ℝ) ^ (m + 1) =
            (pb + m * Δ + Δ) / 3 * (1 / 3 : ℝ) ^ m := by push_cast; ring
        rw [h3]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      exact h2.trans ih
  have hHsmall : ∀ m : ℕ, m0 ≤ m →
      (pb + m * Δ) * |∑ j, (if x j ≤ 1 / 4 then d j else 0) * x j ^ m| ≤ 1 / 100 := by
    intro m hm
    have hgpos : 0 < pb + m * Δ := by linarith [hgm_ge m hm]
    have h1 := hH m
    have h2 := hmono m hm
    have h3 : (1 / 3 : ℝ) ^ m0 ≤ (1 / 3 : ℝ) ^ (8 * q) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm08
    have h4 : (24 : ℝ) ^ q * (1 / 3 : ℝ) ^ (8 * q) = (24 * (1 / 3) ^ 8) ^ q := by
      rw [pow_mul, ← mul_pow]
    have h5 : (24 * (1 / 3 : ℝ) ^ 8) ^ q ≤ 24 * (1 / 3 : ℝ) ^ 8 :=
      pow_le_of_le_one (by positivity) (by norm_num) (by omega)
    have h6 : (24 : ℝ) ^ q * (1 / 3 : ℝ) ^ m0 ≤ 24 * (1 / 3 : ℝ) ^ 8 := by
      calc (24 : ℝ) ^ q * (1 / 3 : ℝ) ^ m0 ≤ (24 : ℝ) ^ q * (1 / 3 : ℝ) ^ (8 * q) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (24 * (1 / 3) ^ 8) ^ q := h4
        _ ≤ 24 * (1 / 3 : ℝ) ^ 8 := h5
    calc (pb + m * Δ) * |∑ j, (if x j ≤ 1 / 4 then d j else 0) * x j ^ m|
        ≤ (pb + m * Δ) * (11 / 5 / p0 * 24 ^ q * (1 / 3) ^ m) :=
          mul_le_mul_of_nonneg_left h1 hgpos.le
      _ = 11 / 5 / p0 * 24 ^ q * ((pb + m * Δ) * (1 / 3) ^ m) := by ring
      _ ≤ 11 / 5 / p0 * 24 ^ q * ((pb + m0 * Δ) * (1 / 3) ^ m0) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 11 / 5 / p0 * (pb + m0 * Δ) * ((24 : ℝ) ^ q * (1 / 3) ^ m0) := by ring
      _ ≤ 11 / 5 / p0 * (101 / 100 * p0) * (24 * (1 / 3 : ℝ) ^ 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hhi (by positivity)) h6 (by positivity)
            (by positivity)
      _ = 11 / 5 * (101 / 100) * (24 * (1 / 3 : ℝ) ^ 8) := by field_simp
      _ ≤ 1 / 100 := by norm_num
  have hgridL : ∀ m : ℕ, m0 ≤ m → pb + m * Δ ≤ P →
      89 / 100 / (pb + m * Δ) ≤ expSum dL sL (pb + m * Δ) ∧
        expSum dL sL (pb + m * Δ) ≤ 111 / 100 / (pb + m * Δ) := by
    intro m hm hmP
    have hgpos : 0 < pb + m * Δ := by linarith [hgm_ge m hm]
    have h1 := hgridN m hmP
    have h2 := hHsmall m hm
    rw [hLgrid m]
    obtain ⟨fv, hfv⟩ : ∃ fv : ℝ, fv = f (pb + m * Δ) := ⟨_, rfl⟩
    obtain ⟨Hv, hHv⟩ : ∃ Hv : ℝ, Hv = ∑ j, (if x j ≤ 1 / 4 then d j else 0) * x j ^ m :=
      ⟨_, rfl⟩
    rw [← hfv] at h1 ⊢
    rw [← hHv] at h2 ⊢
    have h3 := abs_le.1 h1
    have h4 : |(pb + m * Δ) * Hv| ≤ 1 / 100 := by
      rw [abs_mul, abs_of_pos hgpos]; exact h2
    have h5 := abs_le.1 h4
    constructor
    · rw [div_le_iff₀ hgpos]
      have e : (fv - Hv) * (pb + m * Δ) = (pb + m * Δ) * fv - (pb + m * Δ) * Hv := by ring
      rw [e]
      linarith [h3.1, h5.2]
    · rw [le_div_iff₀ hgpos]
      have e : (fv - Hv) * (pb + m * Δ) = (pb + m * Δ) * fv - (pb + m * Δ) * Hv := by ring
      rw [e]
      linarith [h3.2, h5.1]
  -- the long interval
  have haΔ0 : 0 < 2 * a * Δ := by positivity
  obtain ⟨n1, hn1⟩ : ∃ n1 : ℕ, n1 = ⌊1 / (2 * a * Δ)⌋₊ := ⟨_, rfl⟩
  have hn1a : (n1 : ℝ) * (2 * a * Δ) ≤ 1 := by
    have h1 : (n1 : ℝ) ≤ 1 / (2 * a * Δ) := by
      rw [hn1]; exact Nat.floor_le (by positivity)
    exact (le_div_iff₀ haΔ0).1 h1
  have hn1b : 1 < ((n1 : ℝ) + 1) * (2 * a * Δ) := by
    have h1 : 1 / (2 * a * Δ) < (n1 : ℝ) + 1 := by
      rw [hn1]; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ haΔ0).1 h1
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (n1 : ℝ) * Δ := ⟨_, rfl⟩
  have hD1 : a * D ≤ 1 / 2 := by
    rw [hDdef]
    linarith
  have hD2 : 1 ≤ 4 * a * D := by
    rw [hDdef]
    have h1 : 2 * a * Δ ≤ 1 / 2 := by linarith
    linarith
  have hD0 : 0 < D := by
    by_contra h
    push_neg at h
    have h1 : 4 * a * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hg1eq : pb + ((m0 + n1 : ℕ) : ℝ) * Δ = pb + m0 * Δ + D := by
    rw [hDdef]; push_cast; ring
  have hg1P : pb + ((m0 + n1 : ℕ) : ℝ) * Δ ≤ P := by
    rw [hg1eq]
    have h1 : a * (pb + m0 * Δ + D) ≤ a * P := by
      have h2 : a * (pb + m0 * Δ) ≤ a * (101 / 100 * p0) :=
        mul_le_mul_of_nonneg_left hhi ha0.le
      have h3 : a * (pb + m0 * Δ + D) = a * (pb + m0 * Δ) + a * D := by ring
      have h4 : a * (101 / 100 * p0) = 101 / 100 * (a * p0) := by ring
      linarith
    exact le_of_mul_le_mul_left h1 ha0
  have hgmP : ∀ m : ℕ, m ≤ m0 + n1 → pb + m * Δ ≤ P := by
    intro m hm
    have h1 : (m : ℝ) ≤ ((m0 + n1 : ℕ) : ℝ) := by exact_mod_cast hm
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ0.le
    linarith
  have hlong : 2 * (pb + m0 * Δ) + Δ ≤ pb + ((m0 + n1 : ℕ) : ℝ) * Δ := by
    rw [hg1eq]
    have h1 : a * (pb + m0 * Δ + Δ) ≤ a * D := by
      have h2 : pb + m0 * Δ + Δ ≤ 102 / 100 * p0 := by linarith
      have h3 : a * (pb + m0 * Δ + Δ) ≤ a * (102 / 100 * p0) :=
        mul_le_mul_of_nonneg_left h2 ha0.le
      have h4 : a * (102 / 100 * p0) = 102 / 100 * (a * p0) := by ring
      linarith
    have h5 := le_of_mul_le_mul_left h1 ha0
    linarith
  -- the Markov constant
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 4 * Real.exp (a * D) * qr ^ 2 / D + a := ⟨_, rfl⟩
  have hexp : Real.exp (a * D) ≤ 2 :=
    (Real.exp_le_exp.2 hD1).trans exp_half_le_two'
  have hT : 4 * Real.exp (a * D) * qr ^ 2 / D ≤ 32 * (a * qr ^ 2) := by
    rw [div_le_iff₀ hD0]
    have h1 : 4 * Real.exp (a * D) * qr ^ 2 ≤ 8 * qr ^ 2 := by nlinarith
    have h2 : 8 * qr ^ 2 * 1 ≤ 8 * qr ^ 2 * (4 * a * D) :=
      mul_le_mul_of_nonneg_left hD2 (by positivity)
    have h3 : 32 * (a * qr ^ 2) * D = 8 * qr ^ 2 * (4 * a * D) := by ring
    linarith
  have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
  have hκ : κ ≤ 1 / (1000 * p0) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : κ * (1000 * p0) =
        1000 * (4 * Real.exp (a * D) * qr ^ 2 / D * p0) + 1000 * (a * p0) := by
      rw [hκdef]; ring
    have h2 : 4 * Real.exp (a * D) * qr ^ 2 / D * p0 ≤ 32 * (a * qr ^ 2) * p0 :=
      mul_le_mul_of_nonneg_right hT hp0pos.le
    have h3 : 32 * (a * qr ^ 2) * p0 = 32 * cc := by rw [← haq]; ring
    rw [h1]
    linarith
  have hmarkov : ∀ N : ℝ,
      (∀ t ∈ Set.Icc (pb + m0 * Δ) (pb + ((m0 + n1 : ℕ) : ℝ) * Δ), |expSum dL sL t| ≤ N) →
      ∀ t ∈ Set.Icc (pb + m0 * Δ) (pb + ((m0 + n1 : ℕ) : ℝ) * Δ),
        |expSumDeriv dL sL t| ≤ κ * N := by
    intro N hN t ht
    rw [hg1eq] at hN ht
    have h := slow_deriv_bound dL sL ha0.le hsLr hD0 hN t ht
    rw [hκdef, hqr]
    exact h
  exact slow_part_contradiction (expSum dL sL) (expSumDeriv dL sL) (hasDerivAt_expSum' dL sL)
    m0 (m0 + n1) hp0pos hΔ0 hΔ' hm0a hhi hlong
    (fun m hm hm1 => hgridL m hm (hgmP m hm1)) hκ0 hκ hmarkov

/-- **Lemma 5.3** (rate window), with a bound `Q ≥ q` on the number of terms. -/
theorem rate_window (P Q q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (cs ss : Fin q → ℝ) (hs : ∀ j, 0 ≤ ss j)
    (hf : ∀ p : ℕ, 4 ≤ p → p ≤ P → Even p →
      |(p : ℝ) * ∑ j, cs j * Real.exp (-(ss j * p)) - 1| ≤ 1 / 10)
    (p0 : ℝ) (hp0 : 10240 * (Q : ℝ) ≤ p0) (hp0' : p0 ≤ (2 : ℝ)⁻¹ ^ 20 * P / (Q : ℝ) ^ 2) :
    ∃ j, cs j ≠ 0 ∧ (2 : ℝ)⁻¹ ^ 20 / ((Q : ℝ) ^ 2 * p0) < ss j ∧ ss j < 10240 * Q / p0 := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQ1 : (1 : ℝ) ≤ Q := le_trans hqr hqQr
  have hp0pos : 0 < p0 := by nlinarith
  have hsq : (q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hqQr 2
  have h1 : 10240 * (q : ℝ) ≤ p0 := by nlinarith
  have h2 : p0 ≤ (2 : ℝ)⁻¹ ^ 20 * P / (q : ℝ) ^ 2 :=
    hp0'.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
  obtain ⟨j, hj1, hj2, hj3⟩ := rate_window_q P q hq cs ss hs hf p0 h1 h2
  refine ⟨j, hj1, lt_of_le_of_lt ?_ hj2, lt_of_lt_of_le hj3 ?_⟩
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hsq hp0pos.le)
  · exact div_le_div_of_nonneg_right (by nlinarith) hp0pos.le

end

end SampQueryLB.Dev.RateWindow

end

-- ==================== P2M.SampQueryLB.Lemma53 ====================

section

/-!
# Lemma 5.3 (rate window), in the form of the platform statement

Zhou, Suzuki, arXiv:2611.05813, Lemma 5.3 (p. 39). The proof is `RateWindow.rate_window`
(Appendix B of the source); it does not use the hypotheses `8 ≤ P` and `Even P`.
-/

namespace SampQueryLB.Dev

/-- **Lemma 5.3.** -/
theorem lemma_5_3_main (P Q q : ℕ) (_hP : 8 ≤ P) (_hPe : Even P) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (cs ss : Fin q → ℝ) (hs : ∀ j, 0 ≤ ss j)
    (hf : ∀ p : ℕ, 4 ≤ p → p ≤ P → Even p →
      |(p : ℝ) * ∑ j, cs j * Real.exp (-(ss j * p)) - 1| ≤ 1 / 10)
    (p0 : ℝ) (hp0 : 10240 * (Q : ℝ) ≤ p0) (hp0' : p0 ≤ (2 : ℝ)⁻¹ ^ 20 * P / (Q : ℝ) ^ 2) :
    ∃ j, cs j ≠ 0 ∧ (2 : ℝ)⁻¹ ^ 20 / ((Q : ℝ) ^ 2 * p0) < ss j ∧ ss j < 10240 * Q / p0 :=
  RateWindow.rate_window P Q q hq hqQ cs ss hs hf p0 hp0 hp0'

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution (P Q q : ℕ) (hP : 8 ≤ P) (hPe : Even P) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (cs ss : Fin q → ℝ) (hs : ∀ j, 0 ≤ ss j)
    (hf : ∀ p : ℕ, 4 ≤ p → p ≤ P → Even p →
      |(p : ℝ) * ∑ j, cs j * Real.exp (-(ss j * p)) - 1| ≤ 1 / 10)
    (p0 : ℝ) (hp0 : 10240 * (Q : ℝ) ≤ p0) (hp0' : p0 ≤ (2 : ℝ)⁻¹ ^ 20 * P / (Q : ℝ) ^ 2) :
    ∃ j, cs j ≠ 0 ∧ (2 : ℝ)⁻¹ ^ 20 / ((Q : ℝ) ^ 2 * p0) < ss j ∧ ss j < 10240 * Q / p0 :=
  SampQueryLB.Dev.lemma_5_3_main P Q q hP hPe hq hqQ cs ss hs hf p0 hp0 hp0'

end
