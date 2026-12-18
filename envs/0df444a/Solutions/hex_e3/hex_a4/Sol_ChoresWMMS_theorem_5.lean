-- Prove2me | solution 1 for ChoresWMMS.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:15:52.632072+00:00
-- url     : https://prove2.me/submissions/a32dd173-011f-4d17-86d4-49e54aea90a7

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

section Generic

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem wmms_le_of (I : Instance N M) (i : N) (hw : 0 ≤ I.w i) (A : M → N) :
    WMMS I i ≤ I.w i * unfairness I i A := by
  unfold WMMS
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ A)) hw

theorem le_wmms_of (I : Instance N M) (i : N) (hw : 0 ≤ I.w i) (c : ℝ)
    (h : ∀ A : M → N, c ≤ unfairness I i A) : I.w i * c ≤ WMMS I i := by
  unfold WMMS
  exact mul_le_mul_of_nonneg_left (Finset.le_inf' _ _ (fun A _ => h A)) hw

theorem unfairness_le (I : Instance N M) (i : N) (A : M → N) (c : ℝ)
    (h : ∀ j, I.cost i (bundle A j) / I.w j ≤ c) : unfairness I i A ≤ c :=
  Finset.sup'_le _ _ (fun j _ => h j)

theorem cost_bundle_eq (I : Instance N M) (i : N) (A : M → N) (j : N) :
    I.cost i (bundle A j) = ∑ e, if A e = j then I.v i e else 0 := by
  unfold Instance.cost bundle
  rw [Finset.sum_filter]

/-- Proportionality bound: every unfairness ratio is at least `v_i(M) / ∑ w`. -/
theorem prop_le_unfairness (I : Instance N M) (hw : ∀ j, 0 < I.w j) (i : N) (A : M → N) :
    I.cost i univ ≤ unfairness I i A * ∑ j, I.w j := by
  have hsplit : I.cost i univ = ∑ j, I.cost i (bundle A j) := by
    unfold Instance.cost bundle
    rw [Finset.sum_fiberwise_of_maps_to (g := A) (fun _ _ => Finset.mem_univ _)]
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j)
  have : I.cost i (bundle A j) / I.w j ≤ unfairness I i A := h
  rwa [div_le_iff₀ (hw j)] at this

theorem cost_le_of_mem (I : Instance N M) (hI : I.Valid) (i : N) (A : M → N) (e : M)
    (he : A e = i) : I.v i e ≤ I.cost i (bundle A i) := by
  unfold Instance.cost bundle
  apply Finset.single_le_sum (f := fun e => I.v i e) (fun e _ => hI.2 i e)
  simp [he]

end Generic

theorem sum_fin_val_eq (N c : ℕ) (hc : c < N) (x : ℝ) :
    (∑ e : Fin N, if e.val = c then x else 0) = x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = c then x else 0)]
  rw [Finset.sum_ite_eq']
  simp [hc]

theorem sum_fin_lt (N n : ℕ) (h : n ≤ N) (x : ℝ) :
    (∑ e : Fin N, if e.val < n then x else 0) = n * x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then x else 0)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have h1 : (∑ i ∈ range n, if i < n then x else 0) = ∑ i ∈ range n, x := by
    apply Finset.sum_congr rfl; intro i hi; simp [Finset.mem_range.mp hi]
  have h2 : (∑ i ∈ range d, if n + i < n then x else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i _; simp
  rw [h1, h2]; simp

/-- The number `α = (n + √(5n² − 4n))/(2n)` of Theorem 5. -/
def t5α (n : ℕ) : ℝ := (n + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)

theorem t5α_facts (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ t5α n ∧ (n : ℝ) * t5α n ^ 2 = n * t5α n + (n - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ 5 * (n : ℝ) ^ 2 - 4 * n := by nlinarith
  have hs := Real.sq_sqrt hpos
  have hs0 := Real.sqrt_nonneg (5 * (n : ℝ) ^ 2 - 4 * n)
  unfold t5α
  generalize Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n) = s at hs hs0 ⊢
  have hsn : (n : ℝ) ≤ s := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · have key : (n + s) ^ 2 = 2 * n * (n + s) + 4 * n * (n - 1) := by nlinarith
    rw [div_pow]
    field_simp
    linear_combination hs

/-- Costs of the Theorem 5 instance by (agent index, item index): item `0` is `M_1`, items
`1, …, n−1` form `M_2` and items `n, …, 2n−2` form `M_3`. -/
def t5v (n : ℕ) (α : ℝ) (a i : ℕ) : ℝ :=
  if a = 0 then (if i = 0 then 1 / α else if i < n then 1 / (n * α ^ 2) else 0)
  else (if i < n then 1 / (n * α) else 1 / (n * α ^ 2))

def t5w (n : ℕ) (α : ℝ) (a : ℕ) : ℝ := if a = 0 then 1 / α else 1 / (n * α ^ 2)

def t5I (n : ℕ) : Instance (Fin n) (Fin (n + (n - 1))) :=
  ⟨fun a => t5w n (t5α n) a.val, fun a e => t5v n (t5α n) a.val e.val⟩

section T5
variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)
include hn

theorem t5_valid : (t5I n).Valid := by
  obtain ⟨hα, -⟩ := t5α_facts n hn
  have hα0 : 0 < t5α n := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨fun a => ?_, fun a e => ?_⟩
  · show 0 < t5w n (t5α n) a.val
    unfold t5w; split_ifs <;> positivity
  · show 0 ≤ t5v n (t5α n) a.val e.val
    unfold t5v; split_ifs <;> positivity

theorem t5_sum_w : ∑ a, (t5I n).w a = 1 := by
  obtain ⟨hα, hq⟩ := t5α_facts n hn
  have hα0 : 0 < t5α n := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  show ∑ a : Fin n, t5w n (t5α n) a.val = 1
  rw [Fin.sum_univ_eq_sum_range (fun a => t5w n (t5α n) a)]
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show range n = range (k + 1) by rw [hk], Finset.sum_range_succ']
  have : ∀ i ∈ range k, t5w n (t5α n) (i + 1) = 1 / (n * t5α n ^ 2) := by
    intro i _; unfold t5w; simp
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show t5w n (t5α n) 0 = 1 / t5α n by simp [t5w]]
  have hkn : (k : ℝ) = n - 1 := by rw [hk]; push_cast; ring
  rw [hkn]
  field_simp
  nlinarith

theorem t5_total (a : Fin n) : (t5I n).cost a univ = 1 := by
  obtain ⟨hα, hq⟩ := t5α_facts n hn
  have hα0 : 0 < t5α n := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  show ∑ e : Fin (n + (n - 1)), t5v n (t5α n) a.val e.val = 1
  rw [Fin.sum_univ_eq_sum_range (fun i => t5v n (t5α n) a.val i), Finset.sum_range_add]
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hkn : (k : ℝ) = n - 1 := by rw [hk]; push_cast; ring
  by_cases ha : a.val = 0
  · have h2 : ∑ x ∈ range (n - 1), t5v n (t5α n) a.val (n + x) = 0 := by
      apply Finset.sum_eq_zero; intro i _; unfold t5v; simp [ha]; intro h; omega
    rw [h2, add_zero]
    rw [show range n = range (k + 1) by rw [hk], Finset.sum_range_succ']
    have : ∀ i ∈ range k, t5v n (t5α n) a.val (i + 1) = 1 / (n * t5α n ^ 2) := by
      intro i hi; unfold t5v; simp [ha]; have := Finset.mem_range.mp hi; omega
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [show t5v n (t5α n) a.val 0 = 1 / t5α n by simp [t5v, ha]]
    rw [hkn]; field_simp; nlinarith
  · have h1 : ∀ i ∈ range n, t5v n (t5α n) a.val i = 1 / (n * t5α n) := by
      intro i hi; unfold t5v; simp [ha, Finset.mem_range.mp hi]
    have h2 : ∀ i ∈ range (n - 1), t5v n (t5α n) a.val (n + i) = 1 / (n * t5α n ^ 2) := by
      intro i _; unfold t5v; simp [ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; field_simp; nlinarith

theorem t5_wmms_ge (a : Fin n) : (t5I n).w a ≤ WMMS (t5I n) a := by
  have hV := t5_valid n hn
  have := le_wmms_of (t5I n) a (hV.1 a).le 1 (fun A => by
    have h := prop_le_unfairness (t5I n) hV.1 a A
    rwa [t5_total n hn, t5_sum_w n hn, mul_one] at h)
  simpa using this

theorem t5_wmms_le0 (a : Fin n) (ha : a.val = 0) : WMMS (t5I n) a ≤ (t5I n).w a := by
  obtain ⟨hα, hq⟩ := t5α_facts n hn
  have hα0 : 0 < t5α n := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hV := t5_valid n hn
  let P : Fin (n + (n - 1)) → Fin n := fun e =>
    if h : 1 ≤ e.val ∧ e.val < n then ⟨e.val, h.2⟩ else ⟨0, by omega⟩
  have := wmms_le_of (t5I n) a (hV.1 a).le P
  refine this.trans ?_
  have hu : unfairness (t5I n) a P ≤ 1 := by
    apply unfairness_le
    intro j
    rw [div_le_one (hV.1 j), cost_bundle_eq]
    show (∑ e, if P e = j then t5v n (t5α n) a.val e.val else 0) ≤ t5w n (t5α n) j.val
    by_cases hj : j.val = 0
    · calc (∑ e : Fin (n + (n - 1)), if P e = j then t5v n (t5α n) a.val e.val else 0)
          ≤ ∑ e : Fin (n + (n - 1)), if e.val = 0 then 1 / t5α n else 0 := by
            apply Finset.sum_le_sum; intro e _
            split_ifs with h1 h2
            · unfold t5v; rw [if_pos ha, if_pos h2]
            · have hv : (P e).val = j.val := congrArg Fin.val h1
              simp only [P] at hv
              split_ifs at hv with h3
              · simp only at hv; omega
              · unfold t5v; rw [if_pos ha, if_neg h2, if_neg (by omega)]
            · positivity
            · exact le_refl 0
        _ = t5w n (t5α n) j.val := by
            rw [sum_fin_val_eq _ 0 (by omega)]; unfold t5w; simp [hj]
    · calc (∑ e : Fin (n + (n - 1)), if P e = j then t5v n (t5α n) a.val e.val else 0)
          ≤ ∑ e : Fin (n + (n - 1)), if e.val = j.val then 1 / (n * t5α n ^ 2) else 0 := by
            apply Finset.sum_le_sum; intro e _
            split_ifs with h1 h2
            · have hv : (P e).val = j.val := congrArg Fin.val h1
              simp only [P] at hv
              split_ifs at hv with h3
              · unfold t5v; rw [if_pos ha, if_neg (by omega), if_pos h3.2]
              · simp only at hv; omega
            · have hv : (P e).val = j.val := congrArg Fin.val h1
              simp only [P] at hv
              split_ifs at hv with h3
              · simp only at hv; omega
              · simp only at hv; omega
            · positivity
            · exact le_refl 0
        _ = t5w n (t5α n) j.val := by
            rw [sum_fin_val_eq _ j.val (by omega)]; unfold t5w; simp [hj]
  have := mul_le_mul_of_nonneg_left hu (hV.1 a).le
  simpa using this

theorem t5_wmms_le1 (a : Fin n) (ha : a.val ≠ 0) : WMMS (t5I n) a ≤ (t5I n).w a := by
  obtain ⟨hα, hq⟩ := t5α_facts n hn
  have hα0 : 0 < t5α n := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hV := t5_valid n hn
  let P : Fin (n + (n - 1)) → Fin n := fun e =>
    if h : e.val < n then ⟨0, by omega⟩ else ⟨e.val - (n - 1), by omega⟩
  have := wmms_le_of (t5I n) a (hV.1 a).le P
  refine this.trans ?_
  have hu : unfairness (t5I n) a P ≤ 1 := by
    apply unfairness_le
    intro j
    rw [div_le_one (hV.1 j), cost_bundle_eq]
    show (∑ e, if P e = j then t5v n (t5α n) a.val e.val else 0) ≤ t5w n (t5α n) j.val
    by_cases hj : j.val = 0
    · calc (∑ e : Fin (n + (n - 1)), if P e = j then t5v n (t5α n) a.val e.val else 0)
          ≤ ∑ e : Fin (n + (n - 1)), if e.val < n then 1 / (n * t5α n) else 0 := by
            apply Finset.sum_le_sum; intro e _
            split_ifs with h1 h2
            · unfold t5v; rw [if_neg ha, if_pos h2]
            · have hv : (P e).val = j.val := congrArg Fin.val h1
              simp only [P] at hv
              simp only [dif_neg h2] at hv
              omega
            · positivity
            · exact le_refl 0
        _ = t5w n (t5α n) j.val := by
            rw [sum_fin_lt _ n (by omega)]; unfold t5w; simp [hj]; field_simp
    · calc (∑ e : Fin (n + (n - 1)), if P e = j then t5v n (t5α n) a.val e.val else 0)
          ≤ ∑ e : Fin (n + (n - 1)), if e.val = j.val + (n - 1) then 1 / (n * t5α n ^ 2)
              else 0 := by
            apply Finset.sum_le_sum; intro e _
            split_ifs with h1 h2
            · have hv : (P e).val = j.val := congrArg Fin.val h1
              simp only [P] at hv
              split_ifs at hv with h3
              · simp only at hv; omega
              · unfold t5v; rw [if_neg ha, if_neg h3]
            · have hv : (P e).val = j.val := congrArg Fin.val h1
              simp only [P] at hv
              split_ifs at hv with h3
              · simp only at hv; omega
              · simp only at hv; omega
            · positivity
            · exact le_refl 0
        _ = t5w n (t5α n) j.val := by
            rw [sum_fin_val_eq _ (j.val + (n - 1)) (by omega)]; unfold t5w; simp [hj]
  have := mul_le_mul_of_nonneg_left hu (hV.1 a).le
  simpa using this

theorem t5_wmms (a : Fin n) : WMMS (t5I n) a = (t5I n).w a := by
  apply le_antisymm _ (t5_wmms_ge n hn a)
  by_cases ha : a.val = 0
  · exact t5_wmms_le0 n hn a ha
  · exact t5_wmms_le1 n hn a ha

end T5

end ChoresWMMS

open ChoresWMMS Finset

theorem solution (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ (m : ℕ) (I : Instance (Fin n) (Fin m)),
      I.Valid ∧ I.Normalized ∧ Antitone I.w ∧
      NoAllocationBetterThan I
        ((n + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)) := by
  obtain ⟨hα, hq⟩ := t5α_facts n hn
  have hα0 : 0 < t5α n := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hV := t5_valid n hn
  refine ⟨n + (n - 1), t5I n, hV, t5_sum_w n hn, ?_, ?_⟩
  · intro a b hab
    show t5w n (t5α n) b.val ≤ t5w n (t5α n) a.val
    unfold t5w
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exact absurd (by have : a.val ≤ b.val := hab; omega) h2
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    · exact le_refl _
  · intro A β hβ hA
    change β < t5α n at hβ
    by_cases hc : ∃ e : Fin (n + (n - 1)), e.val < n ∧ (A e).val ≠ 0
    · obtain ⟨e, he, hAe⟩ := hc
      have h1 := hA (A e)
      have h2 := cost_le_of_mem (t5I n) hV (A e) A e rfl
      rw [t5_wmms n hn] at h1
      have hv : (t5I n).v (A e) e = t5α n * (t5I n).w (A e) := by
        show t5v n (t5α n) (A e).val e.val = t5α n * t5w n (t5α n) (A e).val
        unfold t5v t5w; simp [hAe, he]; field_simp
      have hw := hV.1 (A e)
      nlinarith
    · push Not at hc
      have h1 := hA ⟨0, by omega⟩
      rw [t5_wmms n hn] at h1
      have hge : (t5I n).cost ⟨0, by omega⟩ univ ≤ (t5I n).cost ⟨0, by omega⟩ (bundle A ⟨0, by omega⟩) := by
        unfold Instance.cost bundle
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun e => A e = ⟨0, by omega⟩)]
        have : ∑ e ∈ univ.filter (fun e => ¬ A e = ⟨0, by omega⟩), (t5I n).v ⟨0, by omega⟩ e = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          have hn' : ¬ e.val < n := fun h => he (Fin.ext (by simpa using hc e h))
          show t5v n (t5α n) 0 e.val = 0
          unfold t5v; rw [if_pos rfl, if_neg (by omega), if_neg hn']
        rw [this, add_zero]
      rw [t5_total n hn] at hge
      have hw0 : (t5I n).w ⟨0, by omega⟩ = 1 / t5α n := by
        show t5w n (t5α n) 0 = 1 / t5α n
        unfold t5w; simp
      rw [hw0] at h1
      have : β * (1 / t5α n) < 1 := by
        rw [mul_one_div, div_lt_one hα0]; exact hβ
      linarith
