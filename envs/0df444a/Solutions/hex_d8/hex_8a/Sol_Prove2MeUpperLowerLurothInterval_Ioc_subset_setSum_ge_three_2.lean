-- Prove2me | solution 2 for Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_ge_three
-- status  : ACCEPTED   (prove)
-- author  : @andreaskapfer
-- created : 2026-12-09T21:15:58.906345+00:00
-- url     : https://prove2.me/submissions/5ce9bd82-25b8-4f89-ad93-bd88b2e23245

import Mathlib
import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval

open Prove2MeUpperLowerLurothInterval

noncomputable section

/- ==== ported from GravgaardLeeLargeLuroth ==== -/
/-! The large-digit Lüroth sumset theorem of Gravgaard–Lee, Conjecture 2.12.
The witnesses have strictly increasing interleaved digits. -/

open Filter Finset
open scoped Topology Pointwise

namespace GravgaardLeeLargeLuroth

noncomputable section

/-- Scale of a Lüroth cylinder relative to its parent cylinder. -/
def width (d : ℕ) : ℝ := 1 / ((d : ℝ) * ((d : ℝ) - 1))

theorem width_pos {d : ℕ} (hd : 2 ≤ d) : 0 < width d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  unfold width
  positivity

theorem digitTop {d : ℕ} (hd : 2 ≤ d) :
    1 / (d : ℝ) + width d = 1 / ((d : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  unfold width
  field_simp [hd0, hd1]
  ring

/-- Truncated version of the source's Lüroth series. -/
def truncation (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (∏ j ∈ range i, width (a j)) / (a i : ℝ)

theorem prefix_succ (a : ℕ → ℕ) (n : ℕ) :
    truncation a (n + 1) = truncation a n + (∏ j ∈ range n, width (a j)) / (a n : ℝ) := by
  simp [truncation, sum_range_succ]

theorem prefix_head (a : ℕ → ℕ) (n : ℕ) :
    truncation a (n + 1) = 1 / (a 0 : ℝ) + width (a 0) * truncation (fun i => a (i + 1)) n := by
  unfold truncation
  rw [sum_range_succ']
  simp only [range_zero, prod_empty]
  rw [mul_sum, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [prod_range_succ']
  ring

theorem prefix_mem (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) : truncation a n ∈ Set.Icc 0 1 := by
  induction n generalizing a with
  | zero => simp [truncation]
  | succ n ih =>
    have h := ih (fun i => a (i + 1)) (fun i => ha (i + 1))
    have hd : (2 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
    have hw := width_pos (ha 0)
    rw [prefix_head]
    constructor
    · exact add_nonneg (by positivity) (mul_nonneg hw.le h.1)
    · calc
        _ ≤ 1 / (a 0 : ℝ) + width (a 0) * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left h.2 hw.le) _
        _ = 1 / ((a 0 : ℝ) - 1) := by rw [mul_one, digitTop (ha 0)]
        _ ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)

/-- The series value of a Lüroth digit string. -/
def value (a : ℕ → ℕ) : ℝ := ⨆ n, truncation a n

theorem prefix_le_value (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) :
    truncation a n ≤ value a :=
  le_ciSup ⟨1, by rintro _ ⟨i, rfl⟩; exact (prefix_mem a ha i).2⟩ n

theorem value_mem (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) : value a ∈ Set.Ioc 0 1 := by
  constructor
  · have hd : (2 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
    have hp : truncation a 1 = 1 / (a 0 : ℝ) := by simp [truncation]
    exact lt_of_lt_of_le (show 0 < truncation a 1 by rw [hp]; positivity) (prefix_le_value a ha 1)
  · exact ciSup_le (fun n => (prefix_mem a ha n).2)

theorem tendsto_prefix (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) :
    Tendsto (truncation a) atTop (𝓝 (value a)) := by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ ?_)
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (prefix_mem a ha i).2⟩
  intro n
  rw [prefix_succ]
  have hd : (2 : ℝ) ≤ a n := by exact_mod_cast ha n
  exact le_add_of_nonneg_right
    (div_nonneg (prod_nonneg fun j _ => (width_pos (ha j)).le) (by linarith))

theorem value_head (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) :
    value a = 1 / (a 0 : ℝ) + width (a 0) * value (fun i => a (i + 1)) := by
  apply tendsto_nhds_unique ((tendsto_prefix a ha).comp (tendsto_add_atTop_nat 1))
  have h := (tendsto_const_nhds (x := 1 / (a 0 : ℝ))).add
    ((tendsto_prefix (fun i => a (i + 1)) (fun i => ha (i + 1))).const_mul (width (a 0)))
  change Tendsto (fun n => truncation a (n + 1)) atTop _
  simpa only [prefix_head] using h

/-- The digit and affine tail recursion on the half-open source cylinders. -/
def IsExpansion (a : ℕ → ℕ) (y : ℝ) : Prop :=
  ∃ tails : ℕ → ℝ, tails 0 = y ∧ ∀ i,
    tails i ∈ Set.Ioc (1 / (a i : ℝ)) (1 / ((a i : ℝ) - 1)) ∧
      tails i = 1 / (a i : ℝ) + width (a i) * tails (i + 1)

theorem value_isExpansion (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) :
    IsExpansion a (value a) := by
  refine ⟨fun i => value (fun j => a (i + j)), by simp, ?_⟩
  intro i
  have htail := value_mem (fun j => a ((i + 1) + j)) (fun j => ha ((i + 1) + j))
  have heq : value (fun j => a (i + j)) =
      1 / (a i : ℝ) + width (a i) * value (fun j => a ((i + 1) + j)) := by
    have hshift : (fun j => a (i + (j + 1))) = fun j => a ((i + 1) + j) := by
      funext j
      congr 1
      omega
    simpa only [Nat.add_zero, hshift] using
      value_head (fun j => a (i + j)) (fun j => ha (i + j))
  refine ⟨?_, heq⟩
  change value (fun j => a (i + j)) ∈ _
  rw [heq]
  exact ⟨lt_add_of_pos_right _ (mul_pos (width_pos (ha i)) htail.1),
    (add_le_add_right (mul_le_of_le_one_right (width_pos (ha i)).le htail.2) _).trans_eq
      (digitTop (ha i))⟩

private structure State where
  residual : ℝ
  active : ℝ
  waiting : ℝ

private def State.valid (s : State) : Prop :=
  0 < s.residual ∧ s.residual ≤ s.active ∧ s.residual ≤ s.waiting

private def digit (s : State) : ℕ := ⌊s.active / s.residual⌋₊ + 1

private def step (s : State) : State :=
  ⟨s.residual - s.active / (digit s : ℝ), s.waiting, s.active * width (digit s)⟩

private theorem floor_bounds {s : State} (hs : s.valid) :
    2 ≤ digit s ∧
    ((digit s : ℝ) - 1) * s.residual ≤ s.active ∧
    s.active < (digit s : ℝ) * s.residual := by
  obtain ⟨hz, hp, _⟩ := hs
  have hratio : (1 : ℝ) ≤ s.active / s.residual := by
    exact (le_div_iff₀ hz).2 (by simpa using hp)
  have hnonneg := zero_le_one.trans hratio
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one (s.active / s.residual)
  have hd : 1 ≤ ⌊s.active / s.residual⌋₊ := Nat.le_floor (by simpa using hratio)
  refine ⟨by unfold digit; omega, ?_, ?_⟩
  · simpa [digit] using (le_div_iff₀ hz).1 hlo
  · simpa [digit] using (div_lt_iff₀ hz).1 hhi

private theorem step_bounds {s : State} (hs : s.valid) :
    (step s).valid ∧ (step s).residual ≤ s.residual / (digit s : ℝ) := by
  obtain ⟨hd, hlo, hhi⟩ := floor_bounds hs
  obtain ⟨hz, _, hq⟩ := hs
  have hdR : (2 : ℝ) ≤ digit s := by exact_mod_cast hd
  have hd0 : 0 < (digit s : ℝ) := by linarith
  have hd1 : 0 < (digit s : ℝ) - 1 := by linarith
  have hres : 0 < (step s).residual := by
    change 0 < s.residual - s.active / (digit s : ℝ)
    exact sub_pos.mpr ((div_lt_iff₀ hd0).2 (by rwa [mul_comm]))
  have hcontract : (step s).residual ≤ s.residual / (digit s : ℝ) := by
    change s.residual - s.active / (digit s : ℝ) ≤ s.residual / (digit s : ℝ)
    apply (le_div_iff₀ hd0).2
    rw [sub_mul, div_mul_cancel₀ _ hd0.ne']
    nlinarith
  have hscale : s.residual / (digit s : ℝ) ≤ s.active * width (digit s) := by
    change s.residual / (digit s : ℝ) ≤ s.active * (1 / ((digit s : ℝ) * ((digit s : ℝ) - 1)))
    rw [mul_one_div]
    apply (le_div_iff₀ (mul_pos hd0 hd1)).2
    rw [← mul_assoc, div_mul_cancel₀ _ hd0.ne', mul_comm s.residual]
    exact hlo
  refine ⟨⟨hres, ?_, hcontract.trans hscale⟩, hcontract⟩
  exact hcontract.trans ((div_le_self hz.le (by linarith)).trans hq)

private theorem digit_increases {s : State} (hs : s.valid) :
    digit s < digit (step s) := by
  have hnext := step_bounds hs
  have hd : (0 : ℝ) ≤ digit s := Nat.cast_nonneg _
  have hmul : (digit s : ℝ) * (step s).residual ≤ s.residual := by
    rw [mul_comm]
    exact (le_div_iff₀ (by
      have h : (2 : ℝ) ≤ digit s := by exact_mod_cast (floor_bounds hs).1
      linarith)).1 hnext.2
  have hf : digit s ≤ ⌊(step s).active / (step s).residual⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hnext.1.1).2 (hmul.trans hs.2.2))
  change digit s < _ + 1
  omega

private def states (x : ℝ) (n : ℕ) : State := (step^[n]) ⟨x, 1, 1⟩

private theorem states_succ (x : ℝ) (n : ℕ) : states x (n + 1) = step (states x n) := by
  simp [states, Function.iterate_succ_apply']

private theorem states_valid {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (n : ℕ) :
    (states x n).valid := by
  induction n with
  | zero => exact ⟨hx, hx1, hx1⟩
  | succ n ih => rw [states_succ]; exact (step_bounds ih).1

private theorem states_scale (x : ℝ) (n : ℕ) :
    (states x (n + 2)).active =
      (states x n).active * width (digit (states x n)) := by
  rw [states_succ, states_succ x n]
  rfl

private theorem residual_halves {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (n : ℕ) :
    (states x (n + 1)).residual ≤ (states x n).residual / 2 := by
  rw [states_succ]
  have hv := states_valid hx hx1 n
  have hd : (2 : ℝ) ≤ digit (states x n) := by exact_mod_cast (floor_bounds hv).1
  exact (step_bounds hv).2.trans (div_le_div_of_nonneg_left hv.1.le (by norm_num) hd)

private theorem residual_tendsto {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun n => (states x n).residual) atTop (𝓝 0) := by
  have hbound (n : ℕ) : (states x n).residual ≤ x * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [states]
    | succ n ih =>
      calc
        _ ≤ (states x n).residual / 2 := residual_halves hx hx1 n
        _ ≤ (x * (1 / 2 : ℝ) ^ n) / 2 := by linarith
        _ = _ := by rw [pow_succ]; ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul x
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (states_valid hx hx1 n).1.le) hbound

private def digits (x : ℝ) (offset n : ℕ) : ℕ := digit (states x (2 * n + offset))

private theorem prefix_scale (x : ℝ) {offset : ℕ} (hoffset : offset ≤ 1) (n : ℕ) :
    (states x (2 * n + offset)).active = ∏ j ∈ range n, width (digits x offset j) := by
  induction n with
  | zero =>
    have h : offset = 0 ∨ offset = 1 := by omega
    rcases h with rfl | rfl
    · simp [states]
    · simp [states, step]
  | succ n ih =>
    rw [show 2 * (n + 1) + offset = 2 * n + offset + 2 by omega,
      states_scale, ih, prod_range_succ, digits]

private theorem prefix_sum (x : ℝ) (n : ℕ) :
    truncation (digits x 0) n + truncation (digits x 1) n + (states x (2 * n)).residual = x := by
  induction n with
  | zero => simp [truncation, states]
  | succ n ih =>
    have h0 := prefix_scale x (offset := 0) (by omega) n
    have h1 := prefix_scale x (offset := 1) (by omega) n
    have hstep (j : ℕ) : (states x (j + 1)).residual =
        (states x j).residual - (states x j).active / (digit (states x j) : ℝ) := by
      rw [states_succ]
      rfl
    rw [prefix_succ, prefix_succ, ← h0, ← h1,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, hstep, hstep]
    simp only [digits, Nat.add_zero]
    linarith

/-- Every point of the claimed interval is a sum of two Lüroth series
with digits at least `k`, and their interleaved digits strictly increase. -/
theorem interleaved_decomposition {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : 0 < x) (hmax : x ≤ 1 / ((k : ℝ) - 1)) :
    ∃ a b : ℕ → ℕ, (∀ i, k ≤ a i ∧ a i < b i ∧ b i < a (i + 1)) ∧
      IsExpansion a (value a) ∧ IsExpansion b (value b) ∧ value a + value b = x := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have hx1 : x ≤ 1 := hmax.trans ((div_le_iff₀ hk1).2 (by linarith))
  have hstrict : StrictMono (fun n => digit (states x n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [states_succ]
    exact digit_increases (states_valid hx hx1 n)
  have hinit : k ≤ digit (states x 0) := by
    have hbound : ((k : ℝ) - 1) ≤ 1 / x :=
      (le_div_iff₀ hx).2 (by simpa [mul_comm] using (le_div_iff₀ hk1).1 hmax)
    have hfloor : k - 1 ≤ ⌊1 / x⌋₊ := Nat.le_floor (by
      simpa [Nat.cast_sub (by omega : 1 ≤ k)] using hbound)
    change k ≤ ⌊1 / x⌋₊ + 1
    omega
  have ha (n : ℕ) : k ≤ digits x 0 n :=
    hinit.trans (hstrict.monotone (Nat.zero_le _))
  have hb (n : ℕ) : k ≤ digits x 1 n := ha n |>.trans (hstrict (by omega)).le
  have ha2 (n : ℕ) : 2 ≤ digits x 0 n := hk.trans (ha n)
  have hb2 (n : ℕ) : 2 ≤ digits x 1 n := hk.trans (hb n)
  refine ⟨digits x 0, digits x 1, fun i => ⟨ha i, hstrict (by omega), hstrict (by omega)⟩,
    value_isExpansion _ ha2, value_isExpansion _ hb2, ?_⟩
  have hsub := (residual_tendsto hx hx1).comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega)
    tendsto_id)
  have hlim := ((tendsto_prefix _ ha2).add (tendsto_prefix _ hb2)).add hsub
  simp only [add_zero, Function.comp_apply] at hlim
  have heq : (fun n => truncation (digits x 0) n + truncation (digits x 1) n +
      (states x (2 * n)).residual) = fun _ => x := funext (prefix_sum x)
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The `i`-th term of the source's series, using zero-based indexing. -/
def sourceTerm (a : ℕ → ℕ) (i : ℕ) : ℝ :=
  1 / ((a i : ℝ) * ∏ j ∈ range i, ((a j : ℝ) * ((a j : ℝ) - 1)))

theorem value_hasSum (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) :
    HasSum (sourceTerm a) (value a) := by
  have hterm (i : ℕ) :
      sourceTerm a i = (∏ j ∈ range i, width (a j)) / (a i : ℝ) := by
    simp only [sourceTerm, width, div_eq_mul_inv, one_mul]
    rw [mul_inv, ← Finset.prod_inv_distrib]
    exact mul_comm _ _
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) _).2
  · have hpartial : (fun n => ∑ i ∈ range n, sourceTerm a i) = truncation a := by
      funext n
      unfold truncation
      exact sum_congr rfl (fun i _ => hterm i)
    rw [hpartial]
    exact tendsto_prefix a ha
  · rw [hterm]
    exact div_nonneg (prod_nonneg fun j _ => (width_pos (ha j)).le) (Nat.cast_nonneg _)

/-- The source's set of values of infinite digit strings bounded below by `k`. -/
def largeDigitSet (k : ℕ) : Set ℝ :=
  {y | ∃ a : ℕ → ℕ, (∀ i, k ≤ a i) ∧ HasSum (sourceTerm a) y}

/-- The stronger interval containment asserted in the repository proof. -/
theorem interval_subset_sum {k : ℕ} (hk : 2 ≤ k) :
    Set.Ioc (0 : ℝ) (1 / ((k : ℝ) - 1)) ⊆ largeDigitSet k + largeDigitSet k := by
  intro x hx
  obtain ⟨a, b, hd, _, _, hsum⟩ := interleaved_decomposition hk hx.1 hx.2
  have ha (i : ℕ) := (hd i).1
  have hb (i : ℕ) := (ha i).trans (hd i).2.1.le
  exact ⟨value a, ⟨a, ha, value_hasSum a fun i => hk.trans (ha i)⟩,
    value b, ⟨b, hb, value_hasSum b fun i => hk.trans (hb i)⟩, hsum⟩

/-- Gravgaard–Lee, Conjecture 2.12, in its stated positive-length form. -/
theorem conjecture_2_12 {k : ℕ} (hk : 2 ≤ k) :
    ∃ l u : ℝ, l < u ∧ Set.Ioc l u ⊆ largeDigitSet k + largeDigitSet k := by
  refine ⟨0, 1 / ((k : ℝ) - 1), ?_, interval_subset_sum hk⟩
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact one_div_pos.mpr (by linarith)

end

end GravgaardLeeLargeLuroth

/- ==== ported from GravgaardLeeMixedLuroth ==== -/
/-! Gravgaard–Lee's mixed Lüroth sumset. Finite digit alphabets give compact
sets of infinite expansions. The covering argument uses a uniform contraction
after normalizing by the sum of the two cylinder scales. -/

open Filter Finset Set
open scoped Topology Pointwise

namespace GravgaardLeeMixedLuroth

open GravgaardLeeLargeLuroth

noncomputable section

theorem width_le_half {d : ℕ} (hd : 2 ≤ d) : width d ≤ 1 / 2 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (2 : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) from Nat.cast_nonneg d)
      (show 0 ≤ (d : ℝ) - 2 by linarith)]
  unfold width
  exact one_div_le_one_div_of_le (by norm_num) hden

theorem scale_le (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) :
    (∏ j ∈ range n, width (a j)) ≤ (1 / 2 : ℝ) ^ n := by
  calc
    _ ≤ ∏ _j ∈ range n, (1 / 2 : ℝ) :=
      Finset.prod_le_prod (fun j _ => (width_pos (ha j)).le) (fun j _ => width_le_half (ha j))
    _ = _ := by simp

theorem value_truncation (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) :
    value a = truncation a n + (∏ j ∈ range n, width (a j)) * value (fun i => a (n + i)) := by
  induction n generalizing a with
  | zero => simp [truncation]
  | succ n ih =>
    rw [value_head a ha, ih (fun i => a (i + 1)) (fun i => ha (i + 1)),
      prefix_head, prod_range_succ']
    have hshift : (fun i => a (n + i + 1)) = fun i => a (n + 1 + i) := by
      funext i
      congr 1
      omega
    rw [hshift]
    ring

theorem dist_truncation_value (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (n : ℕ) :
    dist (truncation a n) (value a) ≤ (1 / 2 : ℝ) ^ n := by
  have hscale : 0 ≤ ∏ j ∈ range n, width (a j) :=
    prod_nonneg fun j _ => (width_pos (ha j)).le
  have htail := value_mem (fun i => a (n + i)) (fun i => ha (n + i))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (prefix_le_value a ha n)), neg_sub]
  calc
    _ = (∏ j ∈ range n, width (a j)) * value (fun i => a (n + i)) := by
      nth_rw 1 [value_truncation a ha n]
      ring
    _ ≤ _ := (mul_le_of_le_one_right hscale htail.2).trans (scale_le a ha n)

/-- Source digit sets on a finite initial alphabet. -/
def smallDigitSet (m : ℕ) : Set ℝ :=
  {y | ∃ a : ℕ → ℕ, (∀ i, 2 ≤ a i ∧ a i ≤ m) ∧ HasSum (sourceTerm a) y}

theorem mem_smallDigitSet {m : ℕ} {y : ℝ} :
    y ∈ smallDigitSet m ↔ ∃ a : ℕ → ℕ, (∀ i, 2 ≤ a i ∧ a i ≤ m) ∧ value a = y := by
  constructor
  · rintro ⟨a, ha, hy⟩
    exact ⟨a, ha, (value_hasSum a fun i => (ha i).1).unique hy⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, value_hasSum a fun i => (ha i).1⟩

theorem smallDigitSet_nonempty {m : ℕ} (hm : 2 ≤ m) : (smallDigitSet m).Nonempty :=
  ⟨value (fun _ => 2), mem_smallDigitSet.mpr ⟨fun _ => 2, fun _ => ⟨le_rfl, hm⟩, rfl⟩⟩

theorem smallDigitSet_bounds {m : ℕ} {y : ℝ} (hy : y ∈ smallDigitSet m) :
    y ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨a, ha, rfl⟩ := mem_smallDigitSet.mp hy
  exact value_mem a (fun i => (ha i).1)

theorem smallDigitSet_compact {m : ℕ} (hm : 2 ≤ m) : IsCompact (smallDigitSet m) := by
  let code (a : ℕ → Fin (m - 1)) (i : ℕ) : ℕ := (a i).val + 2
  have hcode (a : ℕ → Fin (m - 1)) (i : ℕ) : 2 ≤ code a i ∧ code a i ≤ m := by
    have := (a i).isLt
    dsimp only [code]
    omega
  have hset : smallDigitSet m = Set.range (fun a => value (code a)) := by
    ext y
    rw [mem_smallDigitSet]
    constructor
    · rintro ⟨a, ha, rfl⟩
      let b (i : ℕ) : Fin (m - 1) := ⟨a i - 2, by have := ha i; omega⟩
      refine ⟨b, congrArg value ?_⟩
      funext i
      change a i - 2 + 2 = a i
      have := ha i
      omega
    · rintro ⟨a, rfl⟩
      exact ⟨code a, hcode a, rfl⟩
  rw [hset]
  apply isCompact_range
  have hcont (i : ℕ) (f : ℕ → ℝ) : Continuous (fun a : ℕ → Fin (m - 1) => f (code a i)) :=
    (continuous_of_discreteTopology (f := fun b : Fin (m - 1) => f (b.val + 2))).comp
      (continuous_apply i)
  have ht (n : ℕ) : Continuous (fun a => truncation (code a) n) := by
    unfold truncation
    apply continuous_finsetSum
    intro i _
    have hp : Continuous (fun a => ∏ j ∈ range i, width (code a j)) :=
      continuous_finsetProd _ (fun j _ => hcont j width)
    exact hp.mul (hcont i (fun d => (d : ℝ)⁻¹)) |>.congr (fun _ => by simp [div_eq_mul_inv])
  apply TendstoUniformly.continuous (p := atTop) (F := fun n a => truncation (code a) n) _ (Frequently.of_forall ht)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn a
  rw [dist_comm]
  exact (dist_truncation_value (code a) (fun i => (hcode a i).1) n).trans_lt hn

theorem prepend_smallDigitSet {m d : ℕ} (hd : 2 ≤ d ∧ d ≤ m) {y : ℝ}
    (hy : y ∈ smallDigitSet m) : 1 / (d : ℝ) + width d * y ∈ smallDigitSet m := by
  obtain ⟨a, ha, rfl⟩ := mem_smallDigitSet.mp hy
  let b : ℕ → ℕ
    | 0 => d
    | n + 1 => a n
  have hb (i : ℕ) : 2 ≤ b i ∧ b i ≤ m := by
    cases i with
    | zero => exact hd
    | succ i => exact ha i
  exact mem_smallDigitSet.mpr ⟨b, hb, by simpa only [b] using value_head b (fun i => (hb i).1)⟩

private inductive Slope
  | sixth | third | one | twoThirds | two | four | twelve

private def slope : Slope → ℝ
  | .sixth => 1 / 6
  | .third => 1 / 3
  | .one => 1
  | .twoThirds => 2 / 3
  | .two => 2
  | .four => 4
  | .twelve => 12

private theorem slope_bounds (s : Slope) : 1 / 6 ≤ slope s ∧ slope s ≤ 12 := by
  cases s <;> norm_num [slope]

private def coordinate (s : Slope) (u : ℝ) : ℝ :=
  2 / 5 + 3 * slope s / 11 + u / 64 * (1 + slope s - 2 / 5 - 3 * slope s / 11)

private def low : Slope → ℝ
  | .sixth => 3
  | .one => 7
  | _ => 1

private def high : Slope → ℝ
  | .sixth => 19
  | .twelve => 22
  | _ => 64

private def primary (s : Slope) : Set ℝ := Icc (coordinate s (low s)) (coordinate s (high s))

private def domain : Slope → Set ℝ
  | .sixth => primary .sixth ∪ Icc (coordinate .sixth 28) (coordinate .sixth 64)
  | s => primary s

private theorem primary_subset (s : Slope) : primary s ⊆ domain s := by
  cases s
  · exact Set.subset_union_left
  all_goals exact Set.Subset.rfl

private theorem domain_bounds {s : Slope} {x : ℝ} (hx : x ∈ domain s) :
    0 ≤ x ∧ x ≤ 1 + slope s := by
  cases s <;> norm_num [domain, primary, low, high, coordinate, slope] at hx ⊢
  · rcases hx with h | h <;> constructor <;> linarith [h.1, h.2]
  all_goals constructor <;> linarith [hx.1, hx.2]

private def CanMove (s : Slope) (x : ℝ) : Prop :=
  ∃ (t : Slope) (u : ℝ) (d : ℕ), u ∈ domain t ∧
    ((2 ≤ d ∧ d ≤ 3 ∧ slope t * width d = slope s ∧
        x = 1 / (d : ℝ) + width d * u) ∨
     (2 ≤ d ∧ d ≤ 4 ∧ slope t = slope s * width d ∧
        x = slope s / (d : ℝ) + u))

private theorem leftMove (s t : Slope) (d : ℕ) {x : ℝ} (hd : 2 ≤ d ∧ d ≤ 3)
    (hscale : slope t * width d = slope s)
    (hlo : 1 / (d : ℝ) + width d * coordinate t (low t) ≤ x)
    (hhi : x ≤ 1 / (d : ℝ) + width d * coordinate t (high t)) : CanMove s x := by
  have hw := width_pos hd.1
  let u := (x - 1 / (d : ℝ)) / width d
  have hu : u * width d = x - 1 / (d : ℝ) := div_mul_cancel₀ _ hw.ne'
  refine ⟨t, u, d, primary_subset t ⟨?_, ?_⟩, Or.inl ⟨hd.1, hd.2, hscale, ?_⟩⟩
  · exact (le_div_iff₀ hw).2 (by linarith [mul_comm (width d) (coordinate t (low t))])
  · exact (div_le_iff₀ hw).2 (by linarith [mul_comm (width d) (coordinate t (high t))])
  · linarith [mul_comm (width d) u]

private theorem rightMove (s t : Slope) (d : ℕ) {x : ℝ} (hd : 2 ≤ d ∧ d ≤ 4)
    (hscale : slope t = slope s * width d)
    (hlo : slope s / (d : ℝ) + coordinate t (low t) ≤ x)
    (hhi : x ≤ slope s / (d : ℝ) + coordinate t (high t)) : CanMove s x := by
  refine ⟨t, x - slope s / (d : ℝ), d, primary_subset t ⟨?_, ?_⟩,
    Or.inr ⟨hd.1, hd.2, hscale, ?_⟩⟩ <;> linarith

private theorem certificate (s : Slope) {x : ℝ} (hx : x ∈ domain s) : CanMove s x := by
  cases s
  case sixth =>
    rcases hx with h | h
    · refine leftMove .sixth .one 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [primary, low, high, coordinate, slope, width] at h ⊢
      all_goals linarith [h.1, h.2]
    · refine leftMove .sixth .third 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [low, high, coordinate, slope, width] at h ⊢
      all_goals linarith [h.1, h.2]
  case third =>
    by_cases h : x ≤ coordinate .third 26
    · refine leftMove .third .two 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine leftMove .third .twoThirds 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
  case one =>
    by_cases h : x ≤ coordinate .one (77 / 5)
    · refine rightMove .one .sixth 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine leftMove .one .two 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
  case twoThirds =>
    by_cases h : x ≤ coordinate .twoThirds 34
    · refine leftMove .twoThirds .four 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine rightMove .twoThirds .third 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
  case two =>
    by_cases h : x ≤ coordinate .two 16
    · refine leftMove .two .twelve 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine leftMove .two .four 2 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
  case four =>
    by_cases h : x ≤ coordinate .four 15
    · refine rightMove .four .third 4 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · by_cases h' : x ≤ coordinate .four (55 / 2)
      · refine rightMove .four .twoThirds 3 (by decide) (by norm_num [slope, width]) ?_ ?_
        all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h h' ⊢
        all_goals linarith [hx.1, hx.2]
      · refine rightMove .four .two 2 (by decide) (by norm_num [slope, width]) ?_ ?_
        all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h' ⊢
        all_goals linarith [hx.1, hx.2]
  case twelve =>
    by_cases h : x ≤ coordinate .twelve 9
    · refine rightMove .twelve .one 4 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]
    · refine rightMove .twelve .two 3 (by decide) (by norm_num [slope, width]) ?_ ?_
      all_goals norm_num [domain, primary, low, high, coordinate, slope, width] at hx h ⊢
      all_goals linarith [hx.1, hx.2]

private def target (s : Slope) : Set ℝ :=
  (fun p : ℝ × ℝ => p.1 + slope s * p.2) '' (smallDigitSet 3 ×ˢ smallDigitSet 4)

private theorem target_compact (s : Slope) : IsCompact (target s) :=
  ((smallDigitSet_compact (by decide : 2 ≤ 3)).prod (smallDigitSet_compact (by decide : 2 ≤ 4))).image
    (continuous_fst.add (continuous_const.mul continuous_snd))

private theorem target_nonempty (s : Slope) : (target s).Nonempty :=
  ((smallDigitSet_nonempty (by decide : 2 ≤ 3)).prod (smallDigitSet_nonempty (by decide : 2 ≤ 4))).image _

private theorem target_bounds {s : Slope} {y : ℝ} (hy : y ∈ target s) :
    0 ≤ y ∧ y ≤ 1 + slope s := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hy
  have hslope : 0 ≤ slope s := (by norm_num : (0 : ℝ) ≤ 1 / 6).trans (slope_bounds s).1
  have ha' := smallDigitSet_bounds ha
  have hb' := smallDigitSet_bounds hb
  exact ⟨add_nonneg ha'.1.le (mul_nonneg hslope hb'.1.le),
    add_le_add ha'.2 (mul_le_of_le_one_right hslope hb'.2)⟩

private theorem target_left {s t : Slope} {d : ℕ} (hd : 2 ≤ d ∧ d ≤ 3)
    (hscale : slope t * width d = slope s) {y : ℝ} (hy : y ∈ target t) :
    1 / (d : ℝ) + width d * y ∈ target s := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hy
  refine ⟨⟨1 / (d : ℝ) + width d * a, b⟩, ⟨prepend_smallDigitSet hd ha, hb⟩, ?_⟩
  dsimp
  rw [← hscale]
  ring

private theorem target_right {s t : Slope} {d : ℕ} (hd : 2 ≤ d ∧ d ≤ 4)
    (hscale : slope t = slope s * width d) {y : ℝ} (hy : y ∈ target t) :
    slope s / (d : ℝ) + y ∈ target s := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hy
  refine ⟨⟨a, 1 / (d : ℝ) + width d * b⟩, ⟨ha, prepend_smallDigitSet hd hb⟩, ?_⟩
  dsimp
  rw [hscale]
  ring

private theorem approximate (n : ℕ) (s : Slope) {x : ℝ} (hx : x ∈ domain s) :
    ∃ y ∈ target s, dist x y ≤ (1 + slope s) * (99 / 100 : ℝ) ^ n := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨y, hy⟩ := target_nonempty s
    obtain ⟨hxl, hxu⟩ := domain_bounds hx
    obtain ⟨hyl, hyu⟩ := target_bounds hy
    refine ⟨y, hy, ?_⟩
    rw [pow_zero, mul_one, Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    obtain ⟨t, u, d, hu, hm⟩ := certificate s hx
    obtain ⟨y, hy, hdist⟩ := ih t hu
    have hs := slope_bounds s
    rcases hm with ⟨hd, hd', hscale, rfl⟩ | ⟨hd, hd', hscale, rfl⟩
    · refine ⟨_, target_left ⟨hd, hd'⟩ hscale hy, ?_⟩
      have h := width_le_half hd
      have hw := (width_pos hd).le
      have hcontract : width d * (1 + slope t) ≤ (1 + slope s) * (99 / 100 : ℝ) := by
        linarith [hscale]
      have hdist' : dist (1 / (d : ℝ) + width d * u) (1 / (d : ℝ) + width d * y) =
          width d * dist u y := by
        rw [Real.dist_eq, Real.dist_eq, show
          1 / (d : ℝ) + width d * u - (1 / (d : ℝ) + width d * y) = width d * (u - y) by ring,
          abs_mul, abs_of_nonneg hw]
      rw [hdist', pow_succ]
      calc
        _ ≤ width d * ((1 + slope t) * (99 / 100 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hdist hw
        _ = (width d * (1 + slope t)) * (99 / 100 : ℝ) ^ n := by rw [mul_assoc]
        _ ≤ ((1 + slope s) * (99 / 100 : ℝ)) * (99 / 100 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcontract (by positivity)
        _ = _ := by ring
    · refine ⟨_, target_right ⟨hd, hd'⟩ hscale hy, ?_⟩
      have h := width_le_half hd
      have hcontract : 1 + slope t ≤ (1 + slope s) * (99 / 100 : ℝ) := by
        rw [hscale]
        nlinarith [mul_nonneg (show 0 ≤ slope s by linarith)
          (show 0 ≤ (1 / 2 : ℝ) - width d by linarith)]
      rw [dist_add_left, pow_succ]
      calc
        _ ≤ _ := hdist
        _ ≤ ((1 + slope s) * (99 / 100 : ℝ)) * (99 / 100 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcontract (by positivity)
        _ = _ := by ring

private theorem domain_subset_target (s : Slope) : domain s ⊆ target s := by
  intro x hx
  apply ((target_compact s).isClosed.mem_iff_infDist_zero (target_nonempty s)).2
  apply le_antisymm _ Metric.infDist_nonneg
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
    (by norm_num : (99 / 100 : ℝ) < 1)).const_mul (1 + slope s)
  rw [mul_zero] at hlim
  refine ge_of_tendsto' hlim (fun n => ?_)
  obtain ⟨y, hy, hd⟩ := approximate n s hx
  exact (Metric.infDist_le_dist_of_mem hy).trans hd

/-- Full interval certified in the written proof. -/
theorem interval_subset_sum :
    Icc (2879 / 3520 : ℝ) 2 ⊆ smallDigitSet 3 + smallDigitSet 4 := by
  intro x hx
  have hsource : x ∈ domain .one := by
    norm_num [domain, primary, low, high, coordinate, slope] at hx ⊢
    exact hx
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, heq⟩ := domain_subset_target .one hsource
  exact ⟨a, ha, b, hb, by simpa [slope] using heq⟩

/-- Gravgaard–Lee, Conjecture 2.2, for every real residue modulo one. -/
theorem conjecture_2_2 (x : ℝ) :
    ∃ y ∈ smallDigitSet 3 + smallDigitSet 4, ∃ n : ℤ, x = y + n := by
  refine ⟨x - (⌊x⌋ : ℤ) + 1, interval_subset_sum ?_, ⌊x⌋ - 1, ?_⟩
  · exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  · push_cast
    ring

end

end GravgaardLeeMixedLuroth

/- ==== ported from GravgaardLeeUpperLowerBasic ==== -/
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

Basic source-matched geometry for Conjecture 2.6 in Gravgaard–Lee,
*Decomposition of real numbers into sums of Lüroth sets*, arXiv:2506.12513v2.
The argument being formalized is the existing repository proof in
`results/gravgaard-lee-upper-lower-luroth/DIRECT-REFINEMENT.md`.

This module reuses the actual infinite Lüroth series and its positive-tail
semantics. Its statements are supporting lemmas, not the complete sumset theorem.
-/

open Filter Finset Set
open scoped Topology Pointwise

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

/-- Value of the constant digit `k` string. -/
def endpoint (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) - 1)

/-- The increasing affine inverse of the source Lüroth map on digit `d`. -/
def branch (d : ℕ) (t : ℝ) : ℝ := 1 / (d : ℝ) + width d * t

theorem endpoint_den_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (k : ℝ) * ((k : ℝ) - 1) - 1 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
    (show 0 ≤ (k : ℝ) - 1 by linarith)]

theorem endpoint_pos {k : ℕ} (hk : 2 ≤ k) : 0 < endpoint k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (by linarith) (endpoint_den_pos hk)

theorem endpoint_le_one {k : ℕ} (hk : 2 ≤ k) : endpoint k ≤ 1 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_le_iff₀ (endpoint_den_pos hk)).2
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
    (show 0 ≤ (k : ℝ) from Nat.cast_nonneg k)]

theorem endpoint_le_two_fifths {k : ℕ} (hk : 3 ≤ k) : endpoint k ≤ 2 / 5 := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_le_iff₀ (endpoint_den_pos (by omega))).2
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 3 by linarith)
    (show 0 ≤ 2 * (k : ℝ) - 1 by linarith)]

theorem endpoint_lt_one {k : ℕ} (hk : 3 ≤ k) : endpoint k < 1 :=
  (endpoint_le_two_fifths hk).trans_lt (by norm_num)

theorem one_div_lt_endpoint {k : ℕ} (hk : 2 ≤ k) : 1 / (k : ℝ) < endpoint k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_lt_div_iff₀ (by linarith) (endpoint_den_pos hk)).2
  nlinarith

theorem endpoint_fixed {k : ℕ} (hk : 2 ≤ k) : branch k (endpoint k) = endpoint k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hden := (endpoint_den_pos hk).ne'
  unfold branch endpoint width
  field_simp
  ring

theorem branch_mono {d : ℕ} (hd : 2 ≤ d) : Monotone (branch d) := by
  intro x y hxy
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (width_pos hd).le)

theorem width_antitone {d e : ℕ} (hd : 2 ≤ d) (hde : d ≤ e) : width e ≤ width d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdeR : (d : ℝ) ≤ e := by exact_mod_cast hde
  apply one_div_le_one_div_of_le
  · exact mul_pos (by linarith) (by linarith)
  · nlinarith [mul_nonneg (show 0 ≤ (e : ℝ) - d by linarith)
      (show 0 ≤ (e : ℝ) + d - 1 by linarith)]

theorem branch_antitone_digit {d e : ℕ} (hd : 2 ≤ d) (hde : d ≤ e)
    {t : ℝ} (ht : 0 ≤ t) : branch e t ≤ branch d t := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdeR : (d : ℝ) ≤ e := by exact_mod_cast hde
  exact add_le_add (one_div_le_one_div_of_le (by linarith) hdeR)
    (mul_le_mul_of_nonneg_right (width_antitone hd hde) ht)

theorem truncation_antitone_digits (d e : ℕ → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hde : ∀ i, d i ≤ e i) (n : ℕ) :
    truncation e n ≤ truncation d n := by
  induction n generalizing d e with
  | zero => simp [truncation]
  | succ n ih =>
    rw [prefix_head, prefix_head]
    change branch (e 0) (truncation (fun i => e (i + 1)) n) ≤
      branch (d 0) (truncation (fun i => d (i + 1)) n)
    apply (branch_antitone_digit (hd 0) (hde 0)
      (prefix_mem (fun i => e (i + 1)) (fun i => (hd (i + 1)).trans (hde (i + 1))) n).1).trans
    exact branch_mono (hd 0) (ih _ _ (fun i => hd (i + 1)) (fun i => hde (i + 1)))

theorem value_antitone_digits (d e : ℕ → ℕ)
    (hd : ∀ i, 2 ≤ d i) (hde : ∀ i, d i ≤ e i) : value e ≤ value d := by
  apply ciSup_le
  intro n
  exact (truncation_antitone_digits d e hd hde n).trans (prefix_le_value d hd n)

theorem value_const {k : ℕ} (hk : 2 ≤ k) : value (fun _ => k) = endpoint k := by
  have he := value_head (fun _ => k) (fun _ => hk)
  have hf := endpoint_fixed hk
  change value (fun _ => k) = branch k (value (fun _ => k)) at he
  have hw := width_le_half hk
  unfold branch at he hf
  nlinarith

theorem endpoint_antitone {d e : ℕ} (hd : 2 ≤ d) (hde : d ≤ e) :
    endpoint e ≤ endpoint d := by
  rw [← value_const hd, ← value_const (hd.trans hde)]
  exact value_antitone_digits (fun _ => d) (fun _ => e) (fun _ => hd) (fun _ => hde)

theorem endpoint_lt_top {k : ℕ} (hk : 3 ≤ k) :
    endpoint k < 1 / ((k : ℝ) - 1) := by
  rw [← digitTop (show 2 ≤ k by omega)]
  calc
    endpoint k = branch k (endpoint k) := (endpoint_fixed (by omega)).symm
    _ < 1 / (k : ℝ) + width k * 1 := by
      have hmul := mul_lt_mul_of_pos_left (endpoint_lt_one hk)
        (width_pos (d := k) (by omega))
      dsimp [branch]
      linarith
    _ = _ := by rw [mul_one]

theorem endpoint_lt_one_div {k p : ℕ} (hp : 2 ≤ p) (hpk : p < k) :
    endpoint k < 1 / (p : ℝ) := by
  have htop := endpoint_lt_top (show 3 ≤ p + 1 by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htop
  exact (endpoint_antitone (by omega : 2 ≤ p + 1) (by omega : p + 1 ≤ k)).trans_lt htop

theorem consecutive_width_bound {e : ℕ} (he : 3 ≤ e) : width e ≤ 2 * width (e + 1) := by
  have h : (3 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have he1 : (e : ℝ) - 1 ≠ 0 := by linarith
  have hep : (e : ℝ) + 1 ≠ 0 := by linarith
  unfold width
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  apply (div_le_iff₀ (mul_pos (by linarith : (0 : ℝ) < e) (by linarith : (0 : ℝ) < (e : ℝ) - 1))).2
  field_simp
  nlinarith

/-- The first-side gap is at most twice the left remaining hull.
This is uniform in both digit thresholds, including the equality case `k=3,p=2`. -/
theorem upper_gap_le_two_left {k p : ℕ} (hp : 2 ≤ p) (hpk : p < k) :
    endpoint k * width p ≤ 2 * (1 / (p : ℝ) - endpoint k) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hbound := endpoint_antitone (by omega : 2 ≤ p + 1) (by omega : p + 1 ≤ k)
  suffices hb : endpoint (p + 1) * width p ≤ 2 * (1 / (p : ℝ) - endpoint (p + 1)) by
    calc
      _ ≤ endpoint (p + 1) * width p := mul_le_mul_of_nonneg_right hbound (width_pos hp).le
      _ ≤ _ := hb
      _ ≤ _ := by linarith
  have hden : (0 : ℝ) < ((p : ℝ) + 1) * p - 1 := by nlinarith
  have hc : (p : ℝ) * (1 + 2 * p * (p - 1)) ≤
      2 * (p - 1) * ((p + 1) * p - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith)
      (show 0 ≤ 2 * (p : ℝ) - 1 by linarith)]
  have ha : endpoint (p + 1) * (1 + 2 * (p : ℝ) * (p - 1)) ≤ 2 * (p - 1) := by
    unfold endpoint
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hden).2 hc
  unfold width
  rw [mul_one_div]
  apply (div_le_iff₀ (mul_pos (by linarith : (0 : ℝ) < p)
    (by linarith : (0 : ℝ) < (p : ℝ) - 1))).2
  calc
    endpoint (p + 1) ≤ 2 * ((p : ℝ) - 1) - 2 * endpoint (p + 1) * p * (p - 1) := by
      nlinarith
    _ = (2 * (1 / (p : ℝ) - endpoint (p + 1))) * ((p : ℝ) * (p - 1)) := by
      field_simp

theorem mem_largeDigitSet {k : ℕ} (hk : 2 ≤ k) {y : ℝ} :
    y ∈ largeDigitSet k ↔ ∃ d : ℕ → ℕ, (∀ i, k ≤ d i) ∧ value d = y := by
  constructor
  · rintro ⟨d, hd, hy⟩
    exact ⟨d, hd, (value_hasSum d fun i => hk.trans (hd i)).unique hy⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, value_hasSum d fun i => hk.trans (hd i)⟩

theorem smallDigitSet_endpoint_bounds {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ smallDigitSet k) : x ∈ Icc (endpoint k) 1 := by
  obtain ⟨d, hd, rfl⟩ := mem_smallDigitSet.mp hx
  constructor
  · rw [← value_const hk]
    exact value_antitone_digits d (fun _ => k) (fun i => (hd i).1) (fun i => (hd i).2)
  · exact (value_mem d fun i => (hd i).1).2

theorem largeDigitSet_endpoint_bounds {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : y ∈ largeDigitSet k) : y ∈ Ioc (0 : ℝ) (endpoint k) := by
  obtain ⟨d, hd, rfl⟩ := (mem_largeDigitSet hk).mp hy
  constructor
  · exact (value_mem d fun i => hk.trans (hd i)).1
  · rw [← value_const hk]
    exact value_antitone_digits (fun _ => k) d (fun _ => hk) hd

theorem endpoint_mem_small {k : ℕ} (hk : 2 ≤ k) : endpoint k ∈ smallDigitSet k :=
  mem_smallDigitSet.mpr ⟨fun _ => k, fun _ => ⟨hk, le_rfl⟩, value_const hk⟩

theorem endpoint_mem_large {k : ℕ} (hk : 2 ≤ k) : endpoint k ∈ largeDigitSet k :=
  (mem_largeDigitSet hk).mpr ⟨fun _ => k, fun _ => le_rfl, value_const hk⟩

/-- The exact upper inclusion retains the excluded zero tail. -/
theorem sum_subset_target {k : ℕ} (hk : 2 ≤ k) :
    smallDigitSet k + largeDigitSet k ⊆ Ioc (endpoint k) (1 + endpoint k) := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  have ha := smallDigitSet_endpoint_bounds hk hx
  have hb := largeDigitSet_endpoint_bounds hk hy
  exact ⟨by linarith [ha.1, hb.1], add_le_add ha.2 hb.2⟩

end
end GravgaardLeeUpperLower

/- ==== ported from GravgaardLeeUpperLowerLinked ==== -/
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

The linked-interval geometry in section 1 of the existing
`DIRECT-REFINEMENT.md`. These steps preserve the strict positive residual;
the separate finite refinement that forces a lower-side digit is not assumed.
-/

open Set
open scoped Pointwise

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

theorem lower_gap_identity {k e : ℕ} (he : 2 ≤ e) :
    1 / (e : ℝ) = branch (e + 1) (endpoint k) +
      (1 - endpoint k) * width (e + 1) := by
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have hep : (e : ℝ) + 1 ≠ 0 := by linarith
  unfold branch width
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  field_simp
  ring

theorem lower_branch_ge_previous_gap {k e : ℕ} (hk : 2 ≤ k) (he : 3 ≤ e) :
    endpoint k * width e ≤ branch (e + 1) (endpoint k) := by
  have heR : (3 : ℝ) ≤ e := by exact_mod_cast he
  have hwidth : width e ≤ 1 / ((e : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith [sq_nonneg ((e : ℝ) - 2)]
  have ha := endpoint_pos hk
  calc
    endpoint k * width e ≤ 1 * width e :=
      mul_le_mul_of_nonneg_right (endpoint_le_one hk) (width_pos (by omega)).le
    _ ≤ 1 / ((e : ℝ) + 1) := by simpa using hwidth
    _ ≤ branch (e + 1) (endpoint k) := by
      have hh := mul_nonneg (width_pos (d := e + 1) (by omega)).le ha.le
      simp only [branch, Nat.cast_add, Nat.cast_one]
      linarith

theorem appended_lower_gap_bound {k e : ℕ} (hk : 3 ≤ k) (he : 3 ≤ e) :
    width e * width (k + 1) ≤ width (e + 1) := by
  have hew := consecutive_width_bound he
  have hkw := width_le_half (show 2 ≤ k + 1 by omega)
  have hwe := (width_pos (d := e) (by omega)).le
  nlinarith [mul_le_mul_of_nonneg_left hkw hwe]

theorem twice_lower_gap_le_reciprocal {k e : ℕ} (hk : 2 ≤ k) (he : 3 ≤ e) :
    2 * (1 - endpoint k) * width e ≤ 1 / (e : ℝ) := by
  have heR : (3 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have he1 : (e : ℝ) - 1 ≠ 0 := by linarith
  have ha := endpoint_pos hk
  unfold width
  rw [mul_one_div]
  apply (div_le_iff₀ (mul_pos (by linarith : (0 : ℝ) < e)
    (by linarith : (0 : ℝ) < (e : ℝ) - 1))).2
  have hid : (1 / (e : ℝ)) * ((e : ℝ) * (e - 1)) = e - 1 := by field_simp
  rw [hid]
  linarith

/-- The digit constraints and positive prefix scales of one linked-interval state. -/
structure Frame (k : ℕ) where
  P : ℝ
  Q : ℝ
  p : ℕ
  e : ℕ
  P_pos : 0 < P
  Q_pos : 0 < Q
  p_ge_two : 2 ≤ p
  p_lt_k : p < k
  e_ge_k : k ≤ e

namespace Frame

variable {k : ℕ} (s : Frame k)

include s in
theorem k_ge_three : 3 ≤ k := by have := s.p_ge_two; have := s.p_lt_k; omega
theorem e_ge_three : 3 ≤ s.e := s.k_ge_three.trans s.e_ge_k

def upperWidth : ℝ := s.P * (1 / ((s.p : ℝ) - 1) - endpoint k)
def lowerWidth : ℝ := s.Q * branch s.e (endpoint k)
def upperGap : ℝ := s.P * endpoint k * width s.p
def lowerGap : ℝ := s.Q * (1 - endpoint k) * width (s.e + 1)
def lowerRightWidth : ℝ := s.Q * endpoint k * width s.e
def upperLeftWidth : ℝ := s.P * (1 / (s.p : ℝ) - endpoint k)
def upperRightWidth : ℝ := s.P * (1 - endpoint k) * width s.p

def Linked : Prop := s.upperGap ≤ s.lowerWidth ∧ s.lowerGap ≤ s.upperWidth
def Valid (z : ℝ) : Prop := s.Linked ∧ 0 < z ∧ z ≤ s.upperWidth + s.lowerWidth

theorem upperLeftWidth_pos : 0 < s.upperLeftWidth :=
  mul_pos s.P_pos (sub_pos.mpr (endpoint_lt_one_div s.p_ge_two s.p_lt_k))

theorem upperRightWidth_pos : 0 < s.upperRightWidth := by
  exact mul_pos (mul_pos s.P_pos (sub_pos.mpr (endpoint_lt_one s.k_ge_three)))
    (width_pos s.p_ge_two)

theorem upperGap_pos : 0 < s.upperGap :=
  mul_pos (mul_pos s.P_pos (endpoint_pos (by have := s.k_ge_three; omega)))
    (width_pos s.p_ge_two)

theorem upper_split :
    s.upperWidth = s.upperLeftWidth + s.upperGap + s.upperRightWidth := by
  dsimp [upperWidth, upperLeftWidth, upperGap, upperRightWidth]
  rw [← digitTop s.p_ge_two]
  ring

theorem lower_split : s.lowerWidth = s.Q / s.e + s.lowerRightWidth := by
  dsimp [lowerWidth, lowerRightWidth, branch]
  ring

theorem upper_gap_le_twice_left : s.upperGap ≤ 2 * s.upperLeftWidth := by
  have h := mul_le_mul_of_nonneg_left
    (upper_gap_le_two_left s.p_ge_two s.p_lt_k) s.P_pos.le
  dsimp [upperGap, upperLeftWidth]
  nlinarith

def appendUpper : Frame k where
  P := s.P * width s.p
  Q := s.Q
  p := 2
  e := s.e
  P_pos := mul_pos s.P_pos (width_pos s.p_ge_two)
  Q_pos := s.Q_pos
  p_ge_two := le_rfl
  p_lt_k := by have := s.k_ge_three; omega
  e_ge_k := s.e_ge_k

def appendLower : Frame k where
  P := s.P
  Q := s.Q * width s.e
  p := s.p
  e := k
  P_pos := s.P_pos
  Q_pos := mul_pos s.Q_pos (width_pos (by have := s.e_ge_three; omega))
  p_ge_two := s.p_ge_two
  p_lt_k := s.p_lt_k
  e_ge_k := le_rfl

def discardLower : Frame k where
  P := s.P
  Q := s.Q
  p := s.p
  e := s.e + 1
  P_pos := s.P_pos
  Q_pos := s.Q_pos
  p_ge_two := s.p_ge_two
  p_lt_k := s.p_lt_k
  e_ge_k := by have := s.e_ge_k; omega

@[simp] theorem appendUpper_upperWidth : s.appendUpper.upperWidth = s.upperRightWidth := by
  norm_num [appendUpper, upperWidth, upperRightWidth]
  ring

@[simp] theorem appendUpper_upperGap : s.appendUpper.upperGap = s.upperGap / 2 := by
  norm_num [appendUpper, upperGap, width]
  ring

@[simp] theorem appendUpper_lowerWidth : s.appendUpper.lowerWidth = s.lowerWidth := rfl
@[simp] theorem appendUpper_lowerGap : s.appendUpper.lowerGap = s.lowerGap := rfl

@[simp] theorem appendLower_upperWidth : s.appendLower.upperWidth = s.upperWidth := rfl
@[simp] theorem appendLower_upperGap : s.appendLower.upperGap = s.upperGap := rfl

@[simp] theorem appendLower_lowerWidth : s.appendLower.lowerWidth = s.lowerRightWidth := by
  dsimp [appendLower, lowerWidth, lowerRightWidth]
  rw [endpoint_fixed (by have := s.k_ge_three; omega)]
  ring

theorem appendLower_lowerGap_le : s.appendLower.lowerGap ≤ s.lowerGap := by
  have h := mul_le_mul_of_nonneg_left
    (appended_lower_gap_bound s.k_ge_three s.e_ge_three)
    (mul_pos s.Q_pos (sub_pos.mpr (endpoint_lt_one s.k_ge_three))).le
  dsimp [appendLower, lowerGap]
  nlinarith

@[simp] theorem discardLower_upperWidth : s.discardLower.upperWidth = s.upperWidth := rfl
@[simp] theorem discardLower_upperGap : s.discardLower.upperGap = s.upperGap := rfl

theorem discardLower_lowerGap_le : s.discardLower.lowerGap ≤ s.lowerGap := by
  have h := mul_le_mul_of_nonneg_left
    (width_antitone (by have := s.e_ge_three; omega : 2 ≤ s.e + 1)
      (by omega : s.e + 1 ≤ s.e + 1 + 1))
    (mul_pos s.Q_pos (sub_pos.mpr (endpoint_lt_one s.k_ge_three))).le
  exact h

theorem discardLower_width_ge : s.lowerRightWidth ≤ s.discardLower.lowerWidth := by
  have h := mul_le_mul_of_nonneg_left
    (lower_branch_ge_previous_gap (k := k) (by have := s.k_ge_three; omega) s.e_ge_three)
    s.Q_pos.le
  dsimp [lowerRightWidth, discardLower, lowerWidth]
  nlinarith

theorem lower_gap_sum : s.Q / s.e = s.discardLower.lowerWidth + s.lowerGap := by
  have h := lower_gap_identity (k := k) (show 2 ≤ s.e by have := s.e_ge_three; omega)
  dsimp [discardLower, lowerWidth, lowerGap]
  calc
    s.Q / (s.e : ℝ) = s.Q * (1 / (s.e : ℝ)) := by ring
    _ = _ := by rw [h]; ring

theorem appendLower_valid {z : ℝ} (hz : s.Valid z)
    (hchoose : s.upperGap ≤ s.lowerRightWidth) (hbranch : s.Q / s.e < z) :
    s.appendLower.Valid (z - s.Q / s.e) := by
  refine ⟨⟨?_, ?_⟩, sub_pos.mpr hbranch, ?_⟩
  · simpa using hchoose
  · exact s.appendLower_lowerGap_le.trans hz.1.2
  · simp only [appendLower_upperWidth, appendLower_lowerWidth]
    have hsum := s.lower_split
    linarith [hz.2.2]

theorem discardLower_valid {z : ℝ} (hz : s.Valid z)
    (hchoose : s.upperGap ≤ s.lowerRightWidth) (hbranch : z ≤ s.Q / s.e) :
    s.discardLower.Valid z := by
  refine ⟨⟨hchoose.trans s.discardLower_width_ge, ?_⟩, hz.2.1, ?_⟩
  · exact s.discardLower_lowerGap_le.trans hz.1.2
  · simp only [discardLower_upperWidth]
    have hsum := s.lower_gap_sum
    linarith [hz.1.2]

theorem appendUpper_valid {z : ℝ} (hz : s.Valid z)
    (hchoose : s.lowerRightWidth < s.upperGap)
    (hbranch : s.upperLeftWidth + s.upperGap < z) :
    s.appendUpper.Valid (z - (s.upperLeftWidth + s.upperGap)) := by
  have hk : 2 ≤ k := by have := s.k_ge_three; omega
  have ha := endpoint_pos hk
  have hW := sub_pos.mpr (endpoint_lt_one s.k_ge_three)
  have hscale : s.Q * width s.e < s.P * width s.p := by
    dsimp [lowerRightWidth, upperGap] at hchoose
    nlinarith
  have hlow : s.lowerGap ≤ s.Q * (1 - endpoint k) * width s.e := by
    exact mul_le_mul_of_nonneg_left
      (width_antitone (by have := s.e_ge_three; omega) (by omega : s.e ≤ s.e + 1))
      (mul_pos s.Q_pos hW).le
  have hright : s.lowerGap ≤ s.upperRightWidth := by
    dsimp [upperRightWidth]
    nlinarith [mul_lt_mul_of_pos_left hscale hW]
  refine ⟨⟨?_, ?_⟩, sub_pos.mpr hbranch, ?_⟩
  · simp only [appendUpper_upperGap, appendUpper_lowerWidth]
    linarith [hz.1.1, s.upperGap_pos]
  · simpa using hright
  · simp only [appendUpper_upperWidth, appendUpper_lowerWidth]
    linarith [hz.2.2, s.upper_split]

/-- A sufficiently large lower-digit cutoff makes its largest gap small. -/
theorem exists_small_lower_gap : ∃ e' : ℕ, s.e ≤ e' ∧
    s.Q * (1 - endpoint k) * width (e' + 1) ≤ s.upperLeftWidth := by
  obtain ⟨n, hn⟩ := exists_nat_gt (s.Q * (1 - endpoint k) / s.upperLeftWidth)
  let e' := max s.e (n + 1)
  have he : s.e ≤ e' := le_max_left _ _
  have hne : n < e' := by have := le_max_right s.e (n + 1); omega
  have he3 : 3 ≤ e' := s.e_ge_three.trans he
  have heR : (3 : ℝ) ≤ e' := by exact_mod_cast he3
  have hneR : (n : ℝ) < e' := by exact_mod_cast hne
  have hprod : s.Q * (1 - endpoint k) < (e' : ℝ) * s.upperLeftWidth :=
    (div_lt_iff₀ s.upperLeftWidth_pos).mp (hn.trans hneR)
  have hwidth : width (e' + 1) ≤ 1 / (e' : ℝ) := by
    unfold width
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith [sq_nonneg (e' : ℝ)]
  refine ⟨e', he, ?_⟩
  calc
    s.Q * (1 - endpoint k) * width (e' + 1) ≤
        s.Q * (1 - endpoint k) * (1 / (e' : ℝ)) :=
      mul_le_mul_of_nonneg_left hwidth
        (mul_pos s.Q_pos (sub_pos.mpr (endpoint_lt_one s.k_ge_three))).le
    _ ≤ s.upperLeftWidth := by
      rw [mul_one_div]
      exact (div_le_iff₀ (by linarith : (0 : ℝ) < e')).2 (by nlinarith)

/-- The least cutoff with a small lower gap still leaves enough lower width
to bridge the old upper gap. This is the source's minimal-cutoff argument. -/
theorem exists_linked_left_cutoff : ∃ e' : ℕ, s.e ≤ e' ∧
    s.Q * (1 - endpoint k) * width (e' + 1) ≤ s.upperLeftWidth ∧
    (s.Linked → s.upperGap ≤ s.Q * branch e' (endpoint k)) := by
  let hex := s.exists_small_lower_gap
  let e' := Nat.find hex
  have he : s.e ≤ e' := (Nat.find_spec hex).1
  have hsmall := (Nat.find_spec hex).2
  refine ⟨e', he, hsmall, fun hlink => ?_⟩
  by_cases heq : e' = s.e
  · simpa [heq, lowerWidth] using hlink.1
  have hep : s.e ≤ e' - 1 := by omega
  have hepos : 0 < e' := by have := s.e_ge_three; omega
  have hprev : ¬s.Q * (1 - endpoint k) * width ((e' - 1) + 1) ≤
      s.upperLeftWidth := by
    intro h
    exact Nat.find_min hex (show e' - 1 < Nat.find hex by dsimp [e'] at *; omega) ⟨hep, h⟩
  rw [Nat.sub_add_cancel hepos] at hprev
  have hstrict := lt_of_not_ge hprev
  have he3 : 3 ≤ e' := s.e_ge_three.trans he
  have hrec := mul_le_mul_of_nonneg_left
    (twice_lower_gap_le_reciprocal (k := k) (by have := s.k_ge_three; omega) he3)
    s.Q_pos.le
  have hlast : s.Q / (e' : ℝ) ≤ s.Q * branch e' (endpoint k) := by
    have hpos := mul_nonneg
      (width_pos (d := e') (by omega)).le
      (endpoint_pos (k := k) (by have := s.k_ge_three; omega)).le
    have hh := mul_le_mul_of_nonneg_left
      (show 1 / (e' : ℝ) ≤ branch e' (endpoint k) by dsimp [branch]; linarith)
      s.Q_pos.le
    simpa [div_eq_mul_inv] using hh
  apply le_of_lt
  calc
    s.upperGap ≤ 2 * s.upperLeftWidth := s.upper_gap_le_twice_left
    _ < 2 * (s.Q * (1 - endpoint k) * width e') := by linarith
    _ ≤ s.Q / (e' : ℝ) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hrec
    _ ≤ _ := hlast

/-- Retain the left upper-digit group, normalizing a singleton digit `k`
by appending it immediately. Its relative minimum is unchanged. -/
def discardUpper (e' : ℕ) (he : s.e ≤ e') : Frame k :=
  if hp : s.p + 1 < k then
    { P := s.P, Q := s.Q, p := s.p + 1, e := e'
      P_pos := s.P_pos, Q_pos := s.Q_pos
      p_ge_two := by have := s.p_ge_two; omega
      p_lt_k := hp, e_ge_k := s.e_ge_k.trans he }
  else
    { P := s.P * width k, Q := s.Q, p := 2, e := e'
      P_pos := mul_pos s.P_pos (width_pos (by have := s.k_ge_three; omega))
      Q_pos := s.Q_pos, p_ge_two := le_rfl
      p_lt_k := by have := s.k_ge_three; omega
      e_ge_k := s.e_ge_k.trans he }

theorem discardUpper_lowerWidth (e' : ℕ) (he : s.e ≤ e') :
    (s.discardUpper e' he).lowerWidth = s.Q * branch e' (endpoint k) := by
  unfold discardUpper
  split_ifs <;> rfl

theorem discardUpper_lowerGap (e' : ℕ) (he : s.e ≤ e') :
    (s.discardUpper e' he).lowerGap =
      s.Q * (1 - endpoint k) * width (e' + 1) := by
  unfold discardUpper
  split_ifs <;> rfl

theorem discardUpper_upperWidth (e' : ℕ) (he : s.e ≤ e') :
    (s.discardUpper e' he).upperWidth = s.upperLeftWidth := by
  by_cases hp : s.p + 1 < k
  · simp [discardUpper, hp, upperWidth, upperLeftWidth]
  · have hk_eq : k = s.p + 1 := by have := s.p_lt_k; omega
    have hcast : (k : ℝ) - 1 = (s.p : ℝ) := by simp [hk_eq]
    have hd := digitTop (show 2 ≤ k by have := s.k_ge_three; omega)
    rw [hcast] at hd
    have hf := endpoint_fixed (show 2 ≤ k by have := s.k_ge_three; omega)
    dsimp [branch] at hf
    simp only [discardUpper, hp, ↓reduceDIte, upperWidth, upperLeftWidth]
    norm_num
    calc
      s.P * width k * (1 - endpoint k) =
          s.P * ((1 / (k : ℝ) + width k) -
            (1 / (k : ℝ) + width k * endpoint k)) := by ring
      _ = _ := by rw [hd, hf]; simp [one_div]

theorem discardUpper_upperGap_le (e' : ℕ) (he : s.e ≤ e') :
    (s.discardUpper e' he).upperGap ≤ s.upperGap := by
  have ha := endpoint_pos (k := k) (by have := s.k_ge_three; omega)
  by_cases hp : s.p + 1 < k
  · simp only [discardUpper, hp, ↓reduceDIte, upperGap]
    exact mul_le_mul_of_nonneg_left
      (width_antitone s.p_ge_two (by omega : s.p ≤ s.p + 1)) (mul_pos s.P_pos ha).le
  · have hw := width_antitone s.p_ge_two s.p_lt_k.le
    have hh := mul_le_mul_of_nonneg_left hw (mul_pos s.P_pos ha).le
    have hpos := mul_pos (mul_pos s.P_pos ha)
      (width_pos (d := k) (by have := s.k_ge_three; omega))
    simp only [discardUpper, hp, ↓reduceDIte, upperGap]
    have htwo : width 2 = (1 : ℝ) / 2 := by norm_num [width]
    rw [htwo]
    nlinarith

theorem exists_discardUpper_valid {z : ℝ} (hz : s.Valid z)
    (hbranch : z ≤ s.upperLeftWidth + s.upperGap) :
    ∃ e' : ℕ, ∃ he : s.e ≤ e', (s.discardUpper e' he).Valid z := by
  obtain ⟨e', he, hsmall, hlink⟩ := s.exists_linked_left_cutoff
  refine ⟨e', he, ⟨⟨?_, ?_⟩, hz.2.1, ?_⟩⟩
  · rw [s.discardUpper_lowerWidth]
    exact (s.discardUpper_upperGap_le e' he).trans (hlink hz.1)
  · rw [s.discardUpper_lowerGap, s.discardUpper_upperWidth]
    exact hsmall
  · rw [s.discardUpper_upperWidth, s.discardUpper_lowerWidth]
    linarith [hlink hz.1]

def initial (hk : 3 ≤ k) : Frame k where
  P := 1
  Q := 1
  p := 2
  e := k
  P_pos := by norm_num
  Q_pos := by norm_num
  p_ge_two := le_rfl
  p_lt_k := by omega
  e_ge_k := le_rfl

theorem initial_valid (hk : 3 ≤ k) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    (initial hk).Valid z := by
  have hk2 : 2 ≤ k := by omega
  have ha := endpoint_pos hk2
  have hW := sub_pos.mpr (endpoint_lt_one hk)
  have hw := width_le_half (show 2 ≤ k + 1 by omega)
  have hf := endpoint_fixed hk2
  refine ⟨⟨?_, ?_⟩, hz.1, ?_⟩
  · norm_num [initial, upperGap, lowerWidth, width, hf]
    linarith
  · norm_num [initial, lowerGap, upperWidth]
    nlinarith [mul_le_mul_of_nonneg_left hw hW.le]
  · norm_num [initial, upperWidth, lowerWidth, hf]
    exact hz.2

end Frame

end
end GravgaardLeeUpperLower

/- ==== ported from GravgaardLeeUpperLowerCylinders ==== -/
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

Actual finite-digit cylinders for the interval-refinement proof. Every cylinder
is defined using genuine infinite Lüroth series. The compactness claims here
apply only to the bounded-digit side, not to the lower-bounded-digit side.
-/

open Filter Finset Set
open scoped Topology Pointwise

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

/-- The first upper digit is between `p` and `k`; every later digit is in `2..k`. -/
def upperTail (k p : ℕ) : Set ℝ :=
  {x | ∃ d, p ≤ d ∧ d ≤ k ∧ ∃ y ∈ smallDigitSet k, branch d y = x}

theorem upperTail_mono {k p q : ℕ} (hpq : p ≤ q) : upperTail k q ⊆ upperTail k p := by
  rintro x ⟨d, hqd, hdk, y, hy, rfl⟩
  exact ⟨d, hpq.trans hqd, hdk, y, hy, rfl⟩

theorem branch_subset_upperTail {k p d : ℕ} (hpd : p ≤ d) (hdk : d ≤ k) :
    branch d '' smallDigitSet k ⊆ upperTail k p := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨d, hpd, hdk, y, hy, rfl⟩

theorem upperTail_subset_small {k p : ℕ} (hp : 2 ≤ p) :
    upperTail k p ⊆ smallDigitSet k := by
  rintro x ⟨d, hpd, hdk, y, hy, rfl⟩
  exact prepend_smallDigitSet ⟨hp.trans hpd, hdk⟩ hy

theorem upperTail_of_digits {k p : ℕ} (d : ℕ → ℕ)
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ k) (hp : p ≤ d 0) : value d ∈ upperTail k p := by
  refine ⟨d 0, hp, (hd 0).2, value (fun i => d (i + 1)), ?_, ?_⟩
  · exact mem_smallDigitSet.mpr ⟨_, fun i => hd (i + 1), rfl⟩
  · exact (value_head d fun i => (hd i).1).symm

theorem upperTail_two (k : ℕ) : upperTail k 2 = smallDigitSet k := by
  apply Subset.antisymm (upperTail_subset_small le_rfl)
  intro x hx
  obtain ⟨d, hd, rfl⟩ := mem_smallDigitSet.mp hx
  exact upperTail_of_digits d hd (hd 0).1

theorem upperTail_singleton (k : ℕ) : upperTail k k = branch k '' smallDigitSet k := by
  ext x
  constructor
  · rintro ⟨d, hkd, hdk, y, hy, heq⟩
    have : d = k := by omega
    subst d
    exact ⟨y, hy, heq⟩
  · exact fun hx => branch_subset_upperTail (k := k) (p := k) (d := k) le_rfl le_rfl hx

theorem upperTail_compact {k p : ℕ} (hk : 2 ≤ k) : IsCompact (upperTail k p) := by
  have heq : upperTail k p = ⋃ d ∈ Finset.Icc p k, branch d '' smallDigitSet k := by
    ext x
    simp only [upperTail, Set.mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, Set.mem_image]
    constructor
    · rintro ⟨d, hpd, hdk, y, hy, heq⟩
      exact ⟨d, ⟨hpd, hdk⟩, y, hy, heq⟩
    · rintro ⟨d, ⟨hpd, hdk⟩, y, hy, heq⟩
      exact ⟨d, hpd, hdk, y, hy, heq⟩
  rw [heq]
  exact (Finset.Icc p k).isCompact_biUnion fun d _ =>
    (smallDigitSet_compact hk).image (by unfold branch; fun_prop)

theorem endpoint_mem_upperTail {k p : ℕ} (hk : 2 ≤ k) (hpk : p ≤ k) :
    endpoint k ∈ upperTail k p :=
  ⟨k, hpk, le_rfl, endpoint k, endpoint_mem_small hk, endpoint_fixed hk⟩

theorem upperTail_bounds {k p : ℕ} (hp : 2 ≤ p) {x : ℝ}
    (hx : x ∈ upperTail k p) : x ∈ Icc (endpoint k) (1 / ((p : ℝ) - 1)) := by
  obtain ⟨d, hpd, hdk, y, hy, rfl⟩ := hx
  have hd := hp.trans hpd
  have hk := hd.trans hdk
  refine ⟨(smallDigitSet_endpoint_bounds hk (prepend_smallDigitSet ⟨hd, hdk⟩ hy)).1, ?_⟩
  calc
    branch d y ≤ branch d 1 := branch_mono hd (smallDigitSet_bounds hy).2
    _ ≤ branch p 1 := branch_antitone_digit hp hpd (by norm_num)
    _ = _ := by simpa [branch] using digitTop hp

/-- A scene records both affine prefix translations in addition to its frame. -/
structure Scene (k : ℕ) extends Frame k where
  u : ℝ
  v : ℝ

namespace Scene

variable {k : ℕ} (s : Scene k)

def upperCylinder : Set ℝ := (fun y => s.u + s.P * y) '' upperTail k s.p
def residual (x : ℝ) : ℝ := x - s.u - s.v - s.P * endpoint k
def Valid (x : ℝ) : Prop := s.toFrame.Valid (s.residual x)

theorem upperCylinder_compact : IsCompact s.upperCylinder :=
  (upperTail_compact (by have := s.toFrame.k_ge_three; omega)).image (by fun_prop)

theorem minimum_mem : s.u + s.P * endpoint k ∈ s.upperCylinder := by
  exact ⟨endpoint k, endpoint_mem_upperTail
    (by have := s.toFrame.k_ge_three; omega) s.p_lt_k.le, rfl⟩

theorem upperCylinder_bounds {y : ℝ} (hy : y ∈ s.upperCylinder) :
    y ∈ Icc (s.u + s.P * endpoint k)
      (s.u + s.P * endpoint k + s.toFrame.upperWidth) := by
  obtain ⟨a, ha, rfl⟩ := hy
  have hb := upperTail_bounds s.p_ge_two ha
  have hmin := mul_le_mul_of_nonneg_left hb.1 s.P_pos.le
  have hmax := mul_le_mul_of_nonneg_left hb.2 s.P_pos.le
  dsimp [Frame.upperWidth]
  constructor <;> nlinarith

def appendUpper : Scene k where
  toFrame := s.toFrame.appendUpper
  u := s.u + s.P / s.p
  v := s.v

def appendLower : Scene k where
  toFrame := s.toFrame.appendLower
  u := s.u
  v := s.v + s.Q / s.e

def discardLower : Scene k where
  toFrame := s.toFrame.discardLower
  u := s.u
  v := s.v

def discardUpper (e' : ℕ) (he : s.e ≤ e') : Scene k where
  toFrame := s.toFrame.discardUpper e' he
  u := if s.p + 1 < k then s.u else s.u + s.P / k
  v := s.v

theorem appendUpper_residual (x : ℝ) :
    s.appendUpper.residual x = s.residual x -
      (s.toFrame.upperLeftWidth + s.toFrame.upperGap) := by
  dsimp [appendUpper, residual, Frame.appendUpper, Frame.upperLeftWidth, Frame.upperGap]
  ring

theorem appendLower_residual (x : ℝ) :
    s.appendLower.residual x = s.residual x - s.Q / s.e := by
  dsimp [appendLower, residual, Frame.appendLower]
  ring

theorem discardLower_residual (x : ℝ) : s.discardLower.residual x = s.residual x := rfl

theorem discardUpper_residual (e' : ℕ) (he : s.e ≤ e') (x : ℝ) :
    (s.discardUpper e' he).residual x = s.residual x := by
  by_cases hp : s.p + 1 < k
  · simp [discardUpper, Frame.discardUpper, hp, residual]
  · have hf := endpoint_fixed (show 2 ≤ k by have := s.toFrame.k_ge_three; omega)
    dsimp [branch] at hf
    simp only [discardUpper, Frame.discardUpper, hp, ↓reduceDIte, ↓reduceIte, residual]
    have hm := congrArg (fun a : ℝ => s.P * a) hf
    simp only [div_eq_mul_inv, one_mul] at hm ⊢
    nlinarith

theorem appendUpper_subset : s.appendUpper.upperCylinder ⊆ s.upperCylinder := by
  rintro x ⟨y, hy, rfl⟩
  have hy' : y ∈ smallDigitSet k := by simpa [appendUpper, Frame.appendUpper, upperTail_two] using hy
  refine ⟨branch s.p y, branch_subset_upperTail le_rfl s.p_lt_k.le ⟨y, hy', rfl⟩, ?_⟩
  dsimp [appendUpper, Frame.appendUpper, branch]
  ring

theorem appendLower_upperCylinder : s.appendLower.upperCylinder = s.upperCylinder := rfl
theorem discardLower_upperCylinder : s.discardLower.upperCylinder = s.upperCylinder := rfl

theorem discardUpper_subset (e' : ℕ) (he : s.e ≤ e') :
    (s.discardUpper e' he).upperCylinder ⊆ s.upperCylinder := by
  by_cases hp : s.p + 1 < k
  · rintro x ⟨y, hy, rfl⟩
    refine ⟨y, ?_, ?_⟩
    · apply upperTail_mono (by omega : s.p ≤ s.p + 1)
      simpa [discardUpper, Frame.discardUpper, hp] using hy
    · simp [discardUpper, Frame.discardUpper, hp]
  · rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ smallDigitSet k := by
      simpa [discardUpper, Frame.discardUpper, hp, upperTail_two] using hy
    refine ⟨branch k y, branch_subset_upperTail s.p_lt_k.le le_rfl ⟨y, hy', rfl⟩, ?_⟩
    simp only [discardUpper, Frame.discardUpper, hp, ↓reduceDIte, ↓reduceIte, branch]
    ring

theorem appendUpper_valid {x : ℝ} (hx : s.Valid x)
    (hchoose : s.toFrame.lowerRightWidth < s.toFrame.upperGap)
    (hbranch : s.toFrame.upperLeftWidth + s.toFrame.upperGap < s.residual x) :
    s.appendUpper.Valid x := by
  change s.toFrame.appendUpper.Valid (s.appendUpper.residual x)
  rw [s.appendUpper_residual]
  exact s.toFrame.appendUpper_valid hx hchoose hbranch

theorem appendLower_valid {x : ℝ} (hx : s.Valid x)
    (hchoose : s.toFrame.upperGap ≤ s.toFrame.lowerRightWidth)
    (hbranch : s.Q / s.e < s.residual x) : s.appendLower.Valid x := by
  change s.toFrame.appendLower.Valid (s.appendLower.residual x)
  rw [s.appendLower_residual]
  exact s.toFrame.appendLower_valid hx hchoose hbranch

theorem discardLower_valid {x : ℝ} (hx : s.Valid x)
    (hchoose : s.toFrame.upperGap ≤ s.toFrame.lowerRightWidth)
    (hbranch : s.residual x ≤ s.Q / s.e) : s.discardLower.Valid x :=
  s.toFrame.discardLower_valid hx hchoose hbranch

theorem exists_discardUpper_valid {x : ℝ} (hx : s.Valid x)
    (hbranch : s.residual x ≤ s.toFrame.upperLeftWidth + s.toFrame.upperGap) :
    ∃ e' : ℕ, ∃ he : s.e ≤ e', (s.discardUpper e' he).Valid x := by
  obtain ⟨e', he, h⟩ := s.toFrame.exists_discardUpper_valid hx hbranch
  refine ⟨e', he, ?_⟩
  change (s.toFrame.discardUpper e' he).Valid ((s.discardUpper e' he).residual x)
  rwa [s.discardUpper_residual]

end Scene

end
end GravgaardLeeUpperLower

/- ==== ported from GravgaardLeeUpperLowerMoves ==== -/
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

Finite refinement to the next appended digit. Group cuts are accelerated to
their first stopping cutoff, retaining the exact positive-target invariant.
This section does not yet force the appended digit to occur on the lower side.
-/

open Set

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

theorem exists_scaled_width_lt {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (e : ℕ) :
    ∃ d : ℕ, e ≤ d ∧ 2 ≤ d ∧ C * width d < L := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / L)
  let d := max e (n + 2)
  have hnlt : n < d := by have := le_max_right e (n + 2); omega
  have hd2 : 2 ≤ d := by have := le_max_right e (n + 2); omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hnR : (n : ℝ) < d := by exact_mod_cast hnlt
  have hprod := (div_lt_iff₀ hL).mp (hn.trans hnR)
  have hwidth : width d ≤ 1 / (d : ℝ) := by
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) by linarith)
      (show 0 ≤ (d : ℝ) - 2 by linarith)]
  refine ⟨d, le_max_left _ _, hd2, ?_⟩
  calc
    C * width d ≤ C * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hwidth hC
    _ < L := by rw [mul_one_div]; exact (div_lt_iff₀ (by linarith)).2 (by nlinarith)

namespace Scene

variable {k : ℕ}

/-- Discarding initial digit groups changes neither prefix translation nor scale. -/
structure Cut (s t : Scene k) : Prop where
  scaleUpper : t.P = s.P
  scaleLower : t.Q = s.Q
  offsetUpper : t.u = s.u
  offsetLower : t.v = s.v
  upperCutoff : s.p ≤ t.p
  lowerCutoff : s.e ≤ t.e
  cylinder : t.upperCylinder ⊆ s.upperCylinder

theorem Cut.refl (s : Scene k) : Cut s s :=
  ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl, Subset.rfl⟩

theorem Cut.trans {s t u : Scene k} (hst : Cut s t) (htu : Cut t u) : Cut s u :=
  ⟨htu.scaleUpper.trans hst.scaleUpper, htu.scaleLower.trans hst.scaleLower,
    htu.offsetUpper.trans hst.offsetUpper, htu.offsetLower.trans hst.offsetLower,
    hst.upperCutoff.trans htu.upperCutoff, hst.lowerCutoff.trans htu.lowerCutoff,
    htu.cylinder.trans hst.cylinder⟩

theorem Cut.residual_eq {s t : Scene k} (h : Cut s t) (x : ℝ) :
    t.residual x = s.residual x := by
  simp only [residual, h.scaleUpper, h.offsetUpper, h.offsetLower]

/-- Exactly one upper digit is appended, after finitely many group cuts. -/
def UpperMove (s t : Scene k) : Prop := ∃ d : ℕ,
  s.p ≤ d ∧ d ≤ k ∧ t.P = s.P * width d ∧ t.u = s.u + s.P / d ∧
  t.Q = s.Q ∧ t.v = s.v ∧ t.p = 2 ∧ s.e ≤ t.e ∧
  t.upperCylinder ⊆ s.upperCylinder

/-- Exactly one lower digit is appended, after finitely many group cuts. -/
def LowerMove (s t : Scene k) : Prop := ∃ d : ℕ,
  s.e ≤ d ∧ t.Q = s.Q * width d ∧ t.v = s.v + s.Q / d ∧ t.e = k ∧
  t.P = s.P ∧ t.u = s.u ∧ s.p ≤ t.p ∧
  t.upperCylinder ⊆ s.upperCylinder

theorem UpperMove.after_cut {s t u : Scene k} (hst : Cut s t) (htu : UpperMove t u) :
    UpperMove s u := by
  obtain ⟨d, hpd, hdk, hP, hu, hQ, hv, hp, he, hc⟩ := htu
  refine ⟨d, hst.upperCutoff.trans hpd, hdk, ?_, ?_, hQ.trans hst.scaleLower,
    hv.trans hst.offsetLower, hp, hst.lowerCutoff.trans he, hc.trans hst.cylinder⟩
  · simpa [hst.scaleUpper] using hP
  · simpa [hst.scaleUpper, hst.offsetUpper] using hu

theorem LowerMove.after_cut {s t u : Scene k} (hst : Cut s t) (htu : LowerMove t u) :
    LowerMove s u := by
  obtain ⟨d, hed, hQ, hv, he, hP, hu, hp, hc⟩ := htu
  refine ⟨d, hst.lowerCutoff.trans hed, ?_, ?_, he, hP.trans hst.scaleUpper,
    hu.trans hst.offsetUpper, hst.upperCutoff.trans hp, hc.trans hst.cylinder⟩
  · simpa [hst.scaleLower] using hQ
  · simpa [hst.scaleLower, hst.offsetLower] using hv

theorem appendUpper_move (s : Scene k) : UpperMove s s.appendUpper :=
  ⟨s.p, le_rfl, s.p_lt_k.le, rfl, rfl, rfl, rfl, rfl, le_rfl, s.appendUpper_subset⟩

theorem appendLower_move (s : Scene k) : LowerMove s s.appendLower :=
  ⟨s.e, le_rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, Subset.rfl⟩

theorem discardUpper_cut (s : Scene k) (e' : ℕ) (he : s.e ≤ e')
    (hp : s.p + 1 < k) : Cut s (s.discardUpper e' he) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, s.discardUpper_subset e' he⟩ <;>
    simp [discardUpper, Frame.discardUpper, hp, he]

theorem discardUpper_move (s : Scene k) (e' : ℕ) (he : s.e ≤ e')
    (hp : ¬s.p + 1 < k) : UpperMove s (s.discardUpper e' he) := by
  refine ⟨k, s.p_lt_k.le, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, s.discardUpper_subset e' he⟩ <;>
    simp [discardUpper, Frame.discardUpper, hp, he]

def raiseLower (s : Scene k) (e' : ℕ) (he : s.e ≤ e') : Scene k where
  toFrame := { s.toFrame with e := e', e_ge_k := s.e_ge_k.trans he }
  u := s.u
  v := s.v

theorem raiseLower_cut (s : Scene k) (e' : ℕ) (he : s.e ≤ e') :
    Cut s (s.raiseLower e' he) :=
  ⟨rfl, rfl, rfl, rfl, le_rfl, he, Subset.rfl⟩

theorem raiseLower_self (s : Scene k) : s.raiseLower s.e le_rfl = s := by
  cases s
  rfl

theorem raiseLower_valid_of_previous (s : Scene k) {x : ℝ} (hx : s.Valid x)
    (d : ℕ) (hed : s.e < d)
    (hg : s.toFrame.upperGap ≤ s.Q * endpoint k * width (d - 1))
    (hz : s.residual x ≤ s.Q / (d - 1 : ℕ)) :
    (s.raiseLower d hed.le).Valid x := by
  have he3 := s.toFrame.e_ge_three
  have hprev3 : 3 ≤ d - 1 := by omega
  have hd1 : 1 ≤ d := by omega
  have ha := endpoint_pos (k := k) (by have := s.toFrame.k_ge_three; omega)
  have hW := sub_pos.mpr (endpoint_lt_one s.toFrame.k_ge_three)
  have hgwidth := lower_branch_ge_previous_gap (k := k)
    (by have := s.toFrame.k_ge_three; omega) hprev3
  rw [Nat.sub_add_cancel hd1] at hgwidth
  have hgwidthQ := mul_le_mul_of_nonneg_left hgwidth s.Q_pos.le
  have hgap := mul_le_mul_of_nonneg_left
    (width_antitone (by omega : 2 ≤ s.e + 1) (by omega : s.e + 1 ≤ d + 1))
    (mul_pos s.Q_pos hW).le
  have hprevGap := mul_le_mul_of_nonneg_left
    (width_antitone (by omega : 2 ≤ s.e + 1) (by omega : s.e + 1 ≤ d))
    (mul_pos s.Q_pos hW).le
  have hid := lower_gap_identity (k := k) (show 2 ≤ d - 1 by omega)
  rw [Nat.sub_add_cancel hd1] at hid
  have hscaled := congrArg (fun a : ℝ => s.Q * a) hid
  change _ ∧ 0 < s.residual x ∧ s.residual x ≤
    s.toFrame.upperWidth + s.Q * branch d (endpoint k)
  refine ⟨⟨?_, ?_⟩, hx.2.1, ?_⟩
  · change s.toFrame.upperGap ≤ s.Q * branch d (endpoint k)
    nlinarith
  · change s.Q * (1 - endpoint k) * width (d + 1) ≤ s.toFrame.upperWidth
    exact hgap.trans hx.1.2
  · have hlink := hx.1.2
    dsimp [Frame.lowerGap] at hlink
    simp only [div_eq_mul_inv, one_mul] at hz hscaled
    nlinarith

/-- The lower-digit cuts stop at a valid state that can append a lower digit
or at a valid state where the upper refinement rule applies. -/
theorem exists_lower_phase (s : Scene k) {x : ℝ} (hx : s.Valid x) :
    ∃ t : Scene k, Cut s t ∧ t.Valid x ∧
      (t.toFrame.lowerRightWidth < t.toFrame.upperGap ∨
        ∃ u : Scene k, LowerMove t u ∧ u.Valid x) := by
  have ha := endpoint_pos (k := k) (by have := s.toFrame.k_ge_three; omega)
  obtain ⟨D, heD, _, hD⟩ := exists_scaled_width_lt (mul_pos s.Q_pos ha).le
    s.toFrame.upperGap_pos s.e
  have hex : ∃ d : ℕ, s.e ≤ d ∧
      (s.Q / d < s.residual x ∨ s.Q * endpoint k * width d < s.toFrame.upperGap) :=
    ⟨D, heD, Or.inr hD⟩
  let d := Nat.find hex
  have hed : s.e ≤ d := (Nat.find_spec hex).1
  have hstop := (Nat.find_spec hex).2
  let t := s.raiseLower d hed
  have ht : t.Valid x := by
    by_cases hd : d = s.e
    · simpa [t, hd, raiseLower_self] using hx
    · have hed' : s.e < d := by omega
      have hpred : s.e ≤ d - 1 := by omega
      have hmin := Nat.find_min hex (show d - 1 < Nat.find hex by
        have := s.toFrame.e_ge_three
        dsimp [d] at *
        omega)
      have hz : s.residual x ≤ s.Q / (d - 1 : ℕ) :=
        le_of_not_gt fun h => hmin ⟨hpred, Or.inl h⟩
      have hg : s.toFrame.upperGap ≤ s.Q * endpoint k * width (d - 1) :=
        le_of_not_gt fun h => hmin ⟨hpred, Or.inr h⟩
      exact s.raiseLower_valid_of_previous hx d hed' hg hz
  refine ⟨t, s.raiseLower_cut d hed, ht, ?_⟩
  by_cases hchoose : t.toFrame.upperGap ≤ t.toFrame.lowerRightWidth
  · right
    have hbranch : t.Q / t.e < t.residual x := by
      rcases hstop with h | h
      · exact h
      · have hc : s.toFrame.upperGap ≤ s.Q * endpoint k * width d := hchoose
        exact False.elim (not_lt_of_ge hc h)
    exact ⟨t.appendLower, t.appendLower_move, t.appendLower_valid ht hchoose hbranch⟩
  · exact Or.inl (lt_of_not_ge hchoose)

/-- Every linked positive state admits a finite valid refinement that appends
one digit on one of the two sides. No infinite or zero-tail conclusion is used. -/
theorem exists_move (s : Scene k) {x : ℝ} (hx : s.Valid x) :
    ∃ t : Scene k, t.Valid x ∧ (UpperMove s t ∨ LowerMove s t) := by
  suffices h : ∀ n : ℕ, ∀ s : Scene k, k - s.p ≤ n → s.Valid x →
      ∃ t : Scene k, t.Valid x ∧ (UpperMove s t ∨ LowerMove s t) from
    h (k - s.p) s le_rfl hx
  intro n
  induction n with
  | zero =>
    intro s hn _
    have := s.p_lt_k
    omega
  | succ n ih =>
    intro s hn hx
    obtain ⟨t, hst, ht, hphase⟩ := s.exists_lower_phase hx
    rcases hphase with hchoose | ⟨u, hmove, hu⟩
    · by_cases hbranch : t.toFrame.upperLeftWidth + t.toFrame.upperGap < t.residual x
      · exact ⟨t.appendUpper, t.appendUpper_valid ht hchoose hbranch,
          Or.inl (UpperMove.after_cut hst t.appendUpper_move)⟩
      · obtain ⟨e', he, hu⟩ := t.exists_discardUpper_valid ht (le_of_not_gt hbranch)
        by_cases hp : t.p + 1 < k
        · have hcut := hst.trans (t.discardUpper_cut e' he hp)
          have hpnext : (t.discardUpper e' he).p = t.p + 1 := by
            simp [discardUpper, Frame.discardUpper, hp]
          have hn' : k - (t.discardUpper e' he).p ≤ n := by
            rw [hpnext]
            have := hst.upperCutoff
            have := t.p_lt_k
            omega
          obtain ⟨v, hv, hmove⟩ := ih _ hn' hu
          refine ⟨v, hv, ?_⟩
          rcases hmove with hmove | hmove
          · exact Or.inl (UpperMove.after_cut hcut hmove)
          · exact Or.inr (LowerMove.after_cut hcut hmove)
        · exact ⟨t.discardUpper e' he, hu,
            Or.inl (UpperMove.after_cut hst (t.discardUpper_move e' he hp))⟩
    · exact ⟨u, hu, Or.inr (LowerMove.after_cut hst hmove)⟩

end Scene

end
end GravgaardLeeUpperLower

/- ==== ported from GravgaardLeeUpperLowerOrbit ==== -/
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

An orbit of genuine upper digits has a geometric prefix scale. If every
scene remains linked, its lower width also tends to zero. The resulting
actual digit expansion cannot have an eventually constant maximal tail.
-/

open Set Finset Filter Topology

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

namespace Frame

variable {k : ℕ} (s : Frame k)

theorem upperWidth_le_scale : s.upperWidth ≤ s.P := by
  have hp : (2 : ℝ) ≤ s.p := by exact_mod_cast s.p_ge_two
  have hrec : 1 / ((s.p : ℝ) - 1) ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show 1 ≤ (s.p : ℝ) - 1 by linarith)
  have ha := endpoint_pos (k := k) (by have := s.k_ge_three; omega)
  dsimp [upperWidth]
  have hP := s.P_pos
  nlinarith [mul_le_mul_of_nonneg_left hrec s.P_pos.le]

theorem lowerWidth_pos : 0 < s.lowerWidth := by
  have he : (0 : ℝ) < s.e := by exact_mod_cast (show 0 < s.e by
    have := s.e_ge_three
    omega)
  have ha := endpoint_pos (k := k) (by have := s.k_ge_three; omega)
  have hw := width_pos (d := s.e) (by have := s.e_ge_three; omega)
  exact mul_pos s.Q_pos (by dsimp [branch]; positivity)

theorem lowerWidth_le_scale : s.lowerWidth ≤ s.Q := by
  have he : (2 : ℝ) ≤ s.e := by exact_mod_cast (show 2 ≤ s.e by
    have := s.e_ge_three
    omega)
  have htop : branch s.e (endpoint k) ≤ 1 / ((s.e : ℝ) - 1) := by
    have h := branch_mono (d := s.e) (by have := s.e_ge_three; omega)
      (endpoint_le_one (k := k) (by have := s.k_ge_three; omega))
    exact h.trans_eq (by
      simpa [branch] using digitTop (show 2 ≤ s.e by have := s.e_ge_three; omega))
  have hrec : 1 / ((s.e : ℝ) - 1) ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show 1 ≤ (s.e : ℝ) - 1 by linarith)
  exact (mul_le_mul_of_nonneg_left (htop.trans hrec) s.Q_pos.le).trans_eq (mul_one s.Q)

theorem lowerWidth_square_bound (h : s.Linked) :
    s.lowerWidth ^ 2 * (1 - endpoint k) ≤ 3 * s.Q * s.P := by
  have he : (3 : ℝ) ≤ s.e := by exact_mod_cast s.e_ge_three
  have hW : 0 < 1 - endpoint k := sub_pos.mpr (endpoint_lt_one s.k_ge_three)
  have htop : branch s.e (endpoint k) ≤ 1 / ((s.e : ℝ) - 1) := by
    have h := branch_mono (d := s.e) (by have := s.e_ge_three; omega)
      (endpoint_le_one (k := k) (by have := s.k_ge_three; omega))
    exact h.trans_eq (by
      simpa [branch] using digitTop (show 2 ≤ s.e by have := s.e_ge_three; omega))
  have hb : 0 ≤ branch s.e (endpoint k) := (mul_pos_iff_of_pos_left s.Q_pos).mp
    s.lowerWidth_pos |>.le
  have hrec : (1 / ((s.e : ℝ) - 1)) ^ 2 ≤ 3 * width (s.e + 1) := by
    have hden : 0 < (s.e : ℝ) * ((s.e : ℝ) + 1) := by positivity
    have hsq : 0 < ((s.e : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hpoly : (s.e : ℝ) * ((s.e : ℝ) + 1) ≤
        3 * ((s.e : ℝ) - 1) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ (s.e : ℝ) - 3 by linarith)
        (show 0 ≤ 2 * (s.e : ℝ) - 1 by linarith)]
    calc
      _ = 1 / (((s.e : ℝ) - 1) ^ 2) := by rw [one_div_pow]
      _ ≤ 3 / ((s.e : ℝ) * ((s.e : ℝ) + 1)) :=
        (div_le_div_iff₀ hsq hden).2 (by nlinarith)
      _ = _ := by
        simp only [width, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_one_div]
        rw [mul_comm ((s.e : ℝ) + 1)]
  have hs : (branch s.e (endpoint k)) ^ 2 ≤ 3 * width (s.e + 1) := by
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (sq_nonneg s.Q) hW.le)
  have hQ := s.Q_pos
  have hgap := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 3 * s.Q by positivity)
  have hupper := mul_le_mul_of_nonneg_left s.upperWidth_le_scale
    (show 0 ≤ 3 * s.Q by positivity)
  dsimp [lowerWidth, lowerGap] at *
  nlinarith

end Frame

namespace Scene

variable {k : ℕ}

/-- One actual lower digit has been appended; the upper cylinder may shrink. -/
def AdvanceLower (s t : Scene k) : Prop := ∃ d : ℕ,
  s.e ≤ d ∧ t.Q = s.Q * width d ∧ t.v = s.v + s.Q / d ∧ t.e = k ∧
  t.upperCylinder ⊆ s.upperCylinder

def CanAdvance (s : Scene k) (x : ℝ) : Prop :=
  ∃ t : Scene k, t.Valid x ∧ AdvanceLower s t

theorem LowerMove.advance {s t : Scene k} (h : LowerMove s t) : AdvanceLower s t := by
  obtain ⟨d, hd, hQ, hv, he, _, _, _, hc⟩ := h
  exact ⟨d, hd, hQ, hv, he, hc⟩

theorem AdvanceLower.after_upper {s t u : Scene k} (hst : UpperMove s t)
    (htu : AdvanceLower t u) : AdvanceLower s u := by
  obtain ⟨_, _, _, _, _, hQ, hv, _, he, hc⟩ := hst
  obtain ⟨d, hd, hQ', hv', he', hc'⟩ := htu
  refine ⟨d, he.trans hd, ?_, ?_, he', hc'.trans hc⟩
  · simpa [hQ] using hQ'
  · simpa [hQ, hv] using hv'

theorem exists_blocked_upper {s : Scene k} {x : ℝ} (hs : s.Valid x)
    (hb : ¬s.CanAdvance x) :
    ∃ t : Scene k, t.Valid x ∧ ¬t.CanAdvance x ∧ UpperMove s t := by
  obtain ⟨t, ht, hm⟩ := s.exists_move hs
  rcases hm with hm | hm
  · refine ⟨t, ht, ?_, hm⟩
    rintro ⟨u, hu, htu⟩
    exact hb ⟨u, hu, htu.after_upper hm⟩
  · exact False.elim (hb ⟨t, ht, hm.advance⟩)

/-- An infinite orbit of actual upper digits, with valid linked states. -/
structure UpperOrbit (s : Scene k) (x : ℝ) where
  state : ℕ → Scene k
  initial : state 0 = s
  valid : ∀ n, (state n).Valid x
  step : ∀ n, UpperMove (state n) (state (n + 1))

namespace UpperOrbit

variable {s : Scene k} {x : ℝ} (o : UpperOrbit s x)

def digit (n : ℕ) : ℕ := Classical.choose (o.step n)

theorem digit_spec (n : ℕ) :
    (o.state n).p ≤ o.digit n ∧ o.digit n ≤ k ∧
    (o.state (n + 1)).P = (o.state n).P * width (o.digit n) ∧
    (o.state (n + 1)).u = (o.state n).u + (o.state n).P / o.digit n ∧
    (o.state (n + 1)).Q = (o.state n).Q ∧
    (o.state (n + 1)).v = (o.state n).v ∧
    (o.state (n + 1)).p = 2 ∧ (o.state n).e ≤ (o.state (n + 1)).e ∧
    (o.state (n + 1)).upperCylinder ⊆ (o.state n).upperCylinder :=
  Classical.choose_spec (o.step n)

theorem digit_bounds (n : ℕ) : 2 ≤ o.digit n ∧ o.digit n ≤ k :=
  ⟨(o.state n).p_ge_two.trans (o.digit_spec n).1, (o.digit_spec n).2.1⟩

theorem scale_eq (n : ℕ) :
    (o.state n).P = s.P * ∏ j ∈ range n, width (o.digit j) := by
  induction n with
  | zero => simp [o.initial]
  | succ n ih => rw [(o.digit_spec n).2.2.1, ih, prod_range_succ]; ring

theorem offset_eq (n : ℕ) : (o.state n).u = s.u + s.P * truncation o.digit n := by
  induction n with
  | zero => simp [o.initial, truncation]
  | succ n ih =>
    rw [(o.digit_spec n).2.2.2.1, ih, o.scale_eq n, prefix_succ]
    ring

theorem lower_scale_eq (n : ℕ) : (o.state n).Q = s.Q := by
  induction n with
  | zero => simp [o.initial]
  | succ n ih => exact (o.digit_spec n).2.2.2.2.1.trans ih

theorem lower_offset_eq (n : ℕ) : (o.state n).v = s.v := by
  induction n with
  | zero => simp [o.initial]
  | succ n ih => exact (o.digit_spec n).2.2.2.2.2.1.trans ih

theorem cylinder_subset (n : ℕ) : (o.state n).upperCylinder ⊆ s.upperCylinder := by
  induction n with
  | zero => simp [o.initial]
  | succ n ih => exact (o.digit_spec n).2.2.2.2.2.2.2.2.trans ih

theorem scale_tendsto : Tendsto (fun n => (o.state n).P) atTop (𝓝 0) := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul s.P
  simp only [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (o.state n).P_pos.le) (fun n => ?_)
  rw [o.scale_eq]
  exact mul_le_mul_of_nonneg_left (scale_le o.digit (fun i => (o.digit_bounds i).1) n)
    s.P_pos.le

theorem offset_tendsto :
    Tendsto (fun n => (o.state n).u) atTop (𝓝 (s.u + s.P * value o.digit)) := by
  simpa only [o.offset_eq] using
    ((tendsto_prefix o.digit (fun i => (o.digit_bounds i).1)).const_mul s.P).const_add s.u

theorem lowerWidth_tendsto :
    Tendsto (fun n => (o.state n).toFrame.lowerWidth) atTop (𝓝 0) := by
  have hW : 0 < 1 - endpoint k := sub_pos.mpr (endpoint_lt_one s.toFrame.k_ge_three)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun n =>
    ha.trans_le (o.state n).toFrame.lowerWidth_pos.le), ?_⟩
  intro b hb
  have hQ := s.Q_pos
  have hε : 0 < b ^ 2 * (1 - endpoint k) / (3 * s.Q) := by positivity
  filter_upwards [(tendsto_order.1 o.scale_tendsto).2 _ hε] with n hn
  have hbound := (o.state n).toFrame.lowerWidth_square_bound (o.valid n).1
  rw [o.lower_scale_eq] at hbound
  have hsmall := (lt_div_iff₀ (show 0 < 3 * s.Q by positivity)).1 hn
  by_contra h
  have hle : b ≤ (o.state n).toFrame.lowerWidth := le_of_not_gt h
  have hsq : b ^ 2 ≤ (o.state n).toFrame.lowerWidth ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right hsq hW.le
  nlinarith

theorem residual_tendsto : Tendsto (fun n => (o.state n).residual x) atTop (𝓝 0) := by
  have hlim := o.scale_tendsto.add o.lowerWidth_tendsto
  simp only [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (o.valid n).2.1.le) (fun n => ?_)
  exact (o.valid n).2.2.trans (add_le_add (o.state n).toFrame.upperWidth_le_scale le_rfl)

theorem value_identity : x = s.u + s.v + s.P * value o.digit := by
  have hv : Tendsto (fun n => (o.state n).v) atTop (𝓝 s.v) := by
    simpa only [o.lower_offset_eq] using tendsto_const_nhds (x := s.v)
  have h := ((tendsto_const_nhds (x := x)).sub o.offset_tendsto).sub hv
  have h' := h.sub (o.scale_tendsto.mul_const (endpoint k))
  have heq := tendsto_nhds_unique o.residual_tendsto h'
  simp only [zero_mul, sub_zero] at heq
  linarith

theorem tail_identity (n : ℕ) :
    x - (o.state n).u - s.v =
      (o.state n).P * value (fun i => o.digit (n + i)) := by
  have hv := o.value_identity
  rw [value_truncation o.digit (fun i => (o.digit_bounds i).1) n] at hv
  rw [o.offset_eq, o.scale_eq]
  nlinarith

theorem nonmax_arbitrarily_late (N : ℕ) : ∃ n, N ≤ n ∧ o.digit n < k := by
  by_contra h
  push Not at h
  have hd : (fun i => o.digit (N + i)) = fun _ => k := by
    funext i
    exact le_antisymm (o.digit_bounds _).2 (h _ (by omega))
  have ht := o.tail_identity N
  rw [hd, value_const (show 2 ≤ k by have := s.toFrame.k_ge_three; omega)] at ht
  have hp := (o.valid N).2.1
  rw [residual, o.lower_offset_eq] at hp
  linarith

end UpperOrbit

def Blocked (k : ℕ) (x : ℝ) := {s : Scene k // s.Valid x ∧ ¬s.CanAdvance x}

def blockedNext {x : ℝ} (s : Blocked k x) : Blocked k x :=
  ⟨Classical.choose (exists_blocked_upper s.property.1 s.property.2),
    (Classical.choose_spec (exists_blocked_upper s.property.1 s.property.2)).1,
    (Classical.choose_spec (exists_blocked_upper s.property.1 s.property.2)).2.1⟩

theorem blockedNext_move {x : ℝ} (s : Blocked k x) :
    UpperMove s.val (blockedNext s).val :=
  (Classical.choose_spec (exists_blocked_upper s.property.1 s.property.2)).2.2

def blockedStates {x : ℝ} (s : Blocked k x) : ℕ → Blocked k x
  | 0 => s
  | n + 1 => blockedNext (blockedStates s n)

def blockedOrbit {x : ℝ} (s : Blocked k x) : UpperOrbit s.val x where
  state n := (blockedStates s n).val
  initial := rfl
  valid n := (blockedStates s n).property.1
  step n := blockedNext_move (blockedStates s n)

end Scene

end
end GravgaardLeeUpperLower

/- ==== ported from GravgaardLeeUpperLowerRepair ==== -/
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

The finite endpoint repair from section 2 of `DIRECT-REFINEMENT.md`.
The sibling cylinder and every repeated digit 2 are actual upper digit
cylinders. The lower digit is chosen by the floor of the positive ratio.
-/

open Set Finset Filter Topology

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

theorem dyadic_scale_between {L T : ℝ} (hL : 0 < L) (hT : L ≤ T) :
    ∃ m : ℕ, L ≤ T * (1 / 2 : ℝ) ^ m ∧ T * (1 / 2 : ℝ) ^ m ≤ 2 * L := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  simp only [mul_zero] at hlim
  have hex : ∃ m : ℕ, T * (1 / 2 : ℝ) ^ m ≤ 2 * L := by
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hlim).2 (2 * L) (by positivity)).exists
    exact ⟨m, hm.le⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases hm : Nat.find hex = 0
  · simpa only [hm, pow_zero, mul_one] using hT
  · obtain ⟨m, hmeq⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hp := Nat.find_min hex (show m < Nat.find hex by omega)
    have hp' : 2 * L < T * (1 / 2 : ℝ) ^ m := lt_of_not_ge hp
    rw [hmeq, pow_succ]
    nlinarith

theorem repeated_two_mem {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : y ∈ smallDigitSet k)
    (m : ℕ) : 1 + (1 / 2 : ℝ) ^ m * (y - 1) ∈ smallDigitSet k := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    have h := prepend_smallDigitSet (d := 2) ⟨le_rfl, hk⟩ ih
    convert h using 1
    norm_num [width, pow_succ]
    ring

/-- The floor choice gives a lower digit beyond the requested cutoff and a
next-branch scale smaller than the available sibling cylinder. -/
theorem repair_digit_exists {k e d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) (hdk : d < k)
    {P Q c : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hc : 0 < c) (hcP : c ≤ P)
    (hsmall : P < Q / ((max e (k * (k - 1) + 3) : ℕ) + 1 : ℝ)) :
    ∃ j : ℕ, e ≤ j ∧ 3 ≤ j ∧ Q / ((j : ℝ) + 1) < c ∧ c ≤ Q / j ∧
      Q * width (j + 1) ≤ P * width (d + 1) := by
  let M := max e (k * (k - 1) + 3)
  let j := ⌊Q / c⌋₊
  have hM : (M : ℝ) < Q / c := by
    have h0 : (0 : ℝ) < M + 1 := by positivity
    have hmul := (lt_div_iff₀ h0).mp hsmall
    apply (lt_div_iff₀ hc).2
    have hMP := mul_le_mul_of_nonneg_left hcP (show 0 ≤ (M : ℝ) by positivity)
    nlinarith
  have hMj : M ≤ j := Nat.le_floor hM.le
  have hej : e ≤ j := (le_max_left _ _).trans hMj
  have hkj : k * (k - 1) + 3 ≤ j := (le_max_right _ _).trans hMj
  have hj3 : 3 ≤ j := by omega
  have hj : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hfloor : (j : ℝ) ≤ Q / c := Nat.floor_le (div_nonneg hQ.le hc.le)
  have hceil : Q / c < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : Q / ((j : ℝ) + 1) < c :=
    (div_lt_iff₀ (by positivity)).2 (by
      have := (div_lt_iff₀ hc).mp hceil
      nlinarith)
  have hhi : c ≤ Q / j := (le_div_iff₀ hj).2 (by
    have := (le_div_iff₀ hc).mp hfloor
    nlinarith)
  refine ⟨j, hej, hj3, hlo, hhi, ?_⟩
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hprod : (k : ℝ) * ((k : ℝ) - 1) ≤ j := by
    have hnat : k * (k - 1) ≤ j := by omega
    have hnatR : ((k * (k - 1) : ℕ) : ℝ) ≤ j := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] using hnatR
  have hrec : 1 / (j : ℝ) ≤ width k :=
    one_div_le_one_div_of_le (by nlinarith) hprod
  calc
    Q * width (j + 1) = (Q / ((j : ℝ) + 1)) / j := by
      simp only [width, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, div_div, mul_one_div]
    _ ≤ c / j := (div_le_div_of_nonneg_right hlo.le hj.le)
    _ ≤ c * width k := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrec hc.le
    _ ≤ P * width k := mul_le_mul_of_nonneg_right hcP (width_pos (by omega)).le
    _ ≤ P * width (d + 1) := mul_le_mul_of_nonneg_left
      (width_antitone (by omega) (by omega)) hP.le

namespace Scene

variable {k : ℕ}

/-- Both suffix digit ranges have been reset after actual digit appends. -/
def fullScene (hk : 3 ≤ k) (P Q u v : ℝ) (hP : 0 < P) (hQ : 0 < Q) : Scene k where
  P := P
  Q := Q
  p := 2
  e := k
  P_pos := hP
  Q_pos := hQ
  p_ge_two := le_rfl
  p_lt_k := by omega
  e_ge_k := le_rfl
  u := u
  v := v

theorem fullScene_linked (hk : 3 ≤ k) {P Q u v : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hupper : P ≤ 2 * Q) (hlower : Q * width (k + 1) ≤ P) :
    (fullScene hk P Q u v hP hQ).toFrame.Linked := by
  have ha := endpoint_pos (k := k) (by omega)
  have hW := sub_pos.mpr (endpoint_lt_one hk)
  change P * endpoint k * width 2 ≤ Q * branch k (endpoint k) ∧
    Q * (1 - endpoint k) * width (k + 1) ≤ P * (1 / ((2 : ℝ) - 1) - endpoint k)
  rw [endpoint_fixed (by omega)]
  norm_num only [show width 2 = (1 : ℝ) / 2 by norm_num [width],
    show (1 / ((2 : ℝ) - 1)) = 1 by norm_num]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hupper ha.le]
  · nlinarith [mul_le_mul_of_nonneg_right hlower hW.le]

theorem fullScene_valid (hk : 3 ≤ k) {P Q u v x : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hupper : P ≤ 2 * Q) (hlower : Q * width (k + 1) ≤ P)
    (hpos : 0 < x - u - v - P * endpoint k)
    (hbound : x - u - v - P * endpoint k ≤ P * (1 - endpoint k) + Q * endpoint k) :
    (fullScene hk P Q u v hP hQ).Valid x := by
  refine ⟨fullScene_linked hk hP hQ hupper hlower, hpos, ?_⟩
  change x - u - v - P * endpoint k ≤
    P * (1 / ((2 : ℝ) - 1) - endpoint k) + Q * branch k (endpoint k)
  simpa only [endpoint_fixed (show 2 ≤ k by omega),
    show (1 / ((2 : ℝ) - 1)) = 1 by norm_num] using hbound

/-- The sibling cylinder followed by any number of digit-2 branches stays
inside the actual original upper cylinder. -/
theorem sibling_cylinder_subset (s : Scene k) {d : ℕ}
    (hpd : s.p ≤ d) (hdk : d < k) (m : ℕ) :
    (fun y => (s.u + s.P / d) - (s.P * width (d + 1) * (1 / 2 : ℝ) ^ m) +
      (s.P * width (d + 1) * (1 / 2 : ℝ) ^ m) * y) '' smallDigitSet k ⊆
      s.upperCylinder := by
  rintro z ⟨y, hy, rfl⟩
  have hd : 2 ≤ d := s.p_ge_two.trans hpd
  have hmem := repeated_two_mem (k := k) (by omega) hy m
  refine ⟨branch (d + 1) (1 + (1 / 2 : ℝ) ^ m * (y - 1)),
    ⟨d + 1, by omega, by omega, _, hmem, rfl⟩, ?_⟩
  have htop := digitTop (d := d + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htop
  have htopP := congrArg (fun a : ℝ => s.P * a) htop
  dsimp [branch]
  simp only [Nat.cast_add, Nat.cast_one]
  simp only [mul_one_div] at htopP
  nlinarith

/-- Given the small sibling cylinder, one of the two adjacent lower digits
restores both links and the strictly positive target interval. -/
theorem repair_from_cylinder (s : Scene k) {x t P' : ℝ} (hP' : 0 < P')
    (hcyl : (fun y => t - P' + P' * y) '' smallDigitSet k ⊆ s.upperCylinder)
    {j : ℕ} (hej : s.e ≤ j) (hj : 3 ≤ j)
    (hlo : s.Q / ((j : ℝ) + 1) < x - s.v - t)
    (hhi : x - s.v - t ≤ s.Q / j)
    (hscale : s.Q * width (j + 1) ≤ P')
    (hscale' : P' ≤ 2 * (s.Q * width (j + 1))) : s.CanAdvance x := by
  let a := endpoint k
  let W := 1 - a
  let c := x - s.v - t
  let Q'' := s.Q * width (j + 1)
  let Q' := s.Q * width j
  have hk := s.toFrame.k_ge_three
  have ha : 0 < a := endpoint_pos (by omega)
  have hW : 0 < W := sub_pos.mpr (endpoint_lt_one hk)
  have hQ'' : 0 < Q'' := mul_pos s.Q_pos (width_pos (by omega))
  have hQ' : 0 < Q' := mul_pos s.Q_pos (width_pos (by omega))
  have hwidth : width (k + 1) ≤ 1 / 2 := width_le_half (by omega)
  have hQQ : Q'' ≤ Q' := mul_le_mul_of_nonneg_left
    (width_antitone (by omega) (by omega)) s.Q_pos.le
  have hQQ' : Q' ≤ 2 * Q'' := by
    have h := mul_le_mul_of_nonneg_left (consecutive_width_bound hj) s.Q_pos.le
    dsimp [Q', Q'']
    nlinarith
  have hsplit : s.Q / j = s.Q / ((j : ℝ) + 1) + Q'' := by
    have h := digitTop (d := j + 1) (by omega)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    have h' := congrArg (fun a : ℝ => s.Q * a) h
    dsimp [Q'']
    rw [mul_add, mul_one_div] at h'
    simpa only [mul_one_div] using h'.symm
  have hcyl' (d : ℕ) (hd : 2 ≤ d) :
      (fullScene hk P' (s.Q * width d) (t - P') (s.v + s.Q / d)
        hP' (mul_pos s.Q_pos (width_pos hd))).upperCylinder ⊆ s.upperCylinder := by
    simpa only [upperCylinder, fullScene, upperTail_two] using hcyl
  by_cases hcase : c ≤ s.Q / ((j : ℝ) + 1) + a * Q''
  · let r := fullScene hk P' Q'' (t - P') (s.v + s.Q / (j + 1 : ℕ)) hP' hQ''
    refine ⟨r, ?_, j + 1, by omega, rfl, rfl, rfl, hcyl' _ (by omega)⟩
    apply fullScene_valid hk hP' hQ'' hscale'
    · have hm := mul_le_mul_of_nonneg_left hwidth hQ''.le
      dsimp [Q''] at *
      nlinarith
    · change 0 < x - (t - P') - (s.v + s.Q / (j + 1 : ℕ)) - P' * a
      simp only [Nat.cast_add, Nat.cast_one]
      have hpos := mul_pos hP' hW
      dsimp [c, W] at *
      nlinarith
    · change x - (t - P') - (s.v + s.Q / (j + 1 : ℕ)) - P' * a ≤ P' * W + Q'' * a
      simp only [Nat.cast_add, Nat.cast_one]
      dsimp [c, W] at *
      nlinarith
  · let r := fullScene hk P' Q' (t - P') (s.v + s.Q / j) hP' hQ'
    refine ⟨r, ?_, j, hej, rfl, rfl, rfl, hcyl' _ (by omega)⟩
    apply fullScene_valid hk hP' hQ'
    · nlinarith
    · have hm := mul_le_mul_of_nonneg_left hwidth hQ'.le
      nlinarith
    · have hcase' : s.Q / ((j : ℝ) + 1) + a * Q'' < c := lt_of_not_ge hcase
      have hWP : W * Q'' ≤ W * P' := mul_le_mul_of_nonneg_left hscale hW.le
      change 0 < x - (t - P') - (s.v + s.Q / j) - P' * a
      dsimp [c, W] at *
      nlinarith
    · change x - (t - P') - (s.v + s.Q / j) - P' * a ≤ P' * W + Q' * a
      have hQa := mul_pos hQ' ha
      dsimp [c, W] at *
      nlinarith

end Scene

end
end GravgaardLeeUpperLower

/- ==== ported from GravgaardLeeUpperLowerForcing ==== -/
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

Every valid linked scene admits a finite refinement with one genuine lower
digit. If ordinary refinement never supplies that digit, an actual upper
orbit and the sibling-cylinder repair contradict this obstruction.
-/

open Set Finset Filter Topology

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

namespace Scene

variable {k : ℕ}

/-- The lower side cannot remain at its excluded zero endpoint: an actual
digit can always be appended while retaining a valid linked scene. -/
theorem canAdvance (s : Scene k) {x : ℝ} (hx : s.Valid x) : s.CanAdvance x := by
  by_contra hb
  let o : UpperOrbit s x := blockedOrbit ⟨s, hx, hb⟩
  let M := max s.e (k * (k - 1) + 3)
  have hQ := s.Q_pos
  have hε : 0 < s.Q / ((M : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 o.scale_tendsto).2 _ hε)
  obtain ⟨n, hn, hd⟩ := o.nonmax_arbitrarily_late N
  let r := o.state n
  let d := o.digit n
  let t := r.u + r.P / d
  let c := x - s.v - t
  have hd2 : 2 ≤ d := (o.digit_bounds n).1
  have htail := o.tail_identity (n + 1)
  have hnext := (o.digit_spec n).2.2.2.1
  have hval := value_mem (fun i => o.digit (n + 1 + i))
    (fun i => (o.digit_bounds _).1)
  have hc_eq : c = (o.state (n + 1)).P * value (fun i => o.digit (n + 1 + i)) := by
    dsimp [c, t, r, d]
    rw [hnext] at htail
    linarith
  have hc : 0 < c := by rw [hc_eq]; exact mul_pos (o.state _).P_pos hval.1
  have hcP : c ≤ r.P := by
    rw [hc_eq]
    calc
      _ ≤ (o.state (n + 1)).P := mul_le_of_le_one_right (o.state _).P_pos.le hval.2
      _ = r.P * width d := (o.digit_spec n).2.2.1
      _ ≤ r.P := by
        have hw := mul_le_mul_of_nonneg_left (width_le_half hd2) r.P_pos.le
        have hP := r.P_pos
        nlinarith
  obtain ⟨j, hej, hj, hlo, hhi, hsize⟩ := repair_digit_exists
    s.toFrame.k_ge_three hd2 hd r.P_pos s.Q_pos hc hcP (hN n hn)
  have hL : 0 < s.Q * width (j + 1) := mul_pos s.Q_pos (width_pos (by omega))
  obtain ⟨m, hm, hm'⟩ := dyadic_scale_between hL hsize
  let P' := r.P * width (d + 1) * (1 / 2 : ℝ) ^ m
  have hP' : 0 < P' := lt_of_lt_of_le hL hm
  have hcyl : (fun y => t - P' + P' * y) '' smallDigitSet k ⊆ s.upperCylinder :=
    (r.sibling_cylinder_subset (o.digit_spec n).1 hd m).trans (o.cylinder_subset n)
  exact hb (s.repair_from_cylinder hP' hcyl hej hj hlo hhi hm hm')

end Scene

end
end GravgaardLeeUpperLower

/- ==== ported from GravgaardLeeUpperLowerConvergence ==== -/
/-! # Gravgaard–Lee's mixed upper/lower Lüroth conjecture

Iterating genuine lower-digit advances produces an actual infinite lower
expansion. Only the bounded-digit upper set is closed in the limiting step.
This proves the full interval inclusion for every threshold at least three.
-/

open Set Finset Filter Topology
open scoped Pointwise

namespace GravgaardLeeUpperLower

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth

noncomputable section

namespace Frame

variable {k : ℕ}

theorem upper_scale_bound (s : Frame k) (hs : s.Linked) :
    s.P ≤ s.Q / (endpoint k * width (k - 1)) := by
  have hk := s.k_ge_three
  have ha := endpoint_pos (k := k) (by omega)
  have hw := width_pos (d := k - 1) (by omega)
  apply (le_div_iff₀ (mul_pos ha hw)).2
  calc
    s.P * (endpoint k * width (k - 1)) ≤ s.upperGap := by
      have h := mul_le_mul_of_nonneg_left
        (width_antitone s.p_ge_two (show s.p ≤ k - 1 by have := s.p_lt_k; omega))
        (mul_pos s.P_pos ha).le
      simpa only [upperGap, mul_assoc] using h
    _ ≤ s.lowerWidth := hs.1
    _ ≤ s.Q := s.lowerWidth_le_scale

end Frame

namespace Scene

variable {k : ℕ}

/-- Each step appends exactly one actual lower digit and keeps the upper
cylinder inside the preceding actual upper cylinder. -/
structure LowerOrbit (s : Scene k) (x : ℝ) where
  state : ℕ → Scene k
  initial : state 0 = s
  valid : ∀ n, (state n).Valid x
  step : ∀ n, AdvanceLower (state n) (state (n + 1))

namespace LowerOrbit

variable {s : Scene k} {x : ℝ} (o : LowerOrbit s x)

def digit (n : ℕ) : ℕ := Classical.choose (o.step n)

theorem digit_spec (n : ℕ) : (o.state n).e ≤ o.digit n ∧
    (o.state (n + 1)).Q = (o.state n).Q * width (o.digit n) ∧
    (o.state (n + 1)).v = (o.state n).v + (o.state n).Q / o.digit n ∧
    (o.state (n + 1)).e = k ∧
    (o.state (n + 1)).upperCylinder ⊆ (o.state n).upperCylinder :=
  Classical.choose_spec (o.step n)

theorem digit_bound (n : ℕ) : k ≤ o.digit n :=
  (o.state n).e_ge_k.trans (o.digit_spec n).1

theorem digit_ge_two (n : ℕ) : 2 ≤ o.digit n :=
  (show 2 ≤ k by have := s.toFrame.k_ge_three; omega).trans (o.digit_bound n)

theorem scale_eq (n : ℕ) :
    (o.state n).Q = s.Q * ∏ j ∈ range n, width (o.digit j) := by
  induction n with
  | zero => simp [o.initial]
  | succ n ih => rw [(o.digit_spec n).2.1, ih, prod_range_succ]; ring

theorem offset_eq (n : ℕ) : (o.state n).v = s.v + s.Q * truncation o.digit n := by
  induction n with
  | zero => simp [o.initial, truncation]
  | succ n ih =>
    rw [(o.digit_spec n).2.2.1, ih, o.scale_eq n, prefix_succ]
    ring

theorem cylinder_subset (n : ℕ) : (o.state n).upperCylinder ⊆ s.upperCylinder := by
  induction n with
  | zero => simp [o.initial]
  | succ n ih => exact (o.digit_spec n).2.2.2.2.trans ih

theorem scale_tendsto : Tendsto (fun n => (o.state n).Q) atTop (𝓝 0) := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul s.Q
  simp only [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (o.state n).Q_pos.le) (fun n => ?_)
  rw [o.scale_eq]
  exact mul_le_mul_of_nonneg_left (scale_le o.digit o.digit_ge_two n) s.Q_pos.le

theorem offset_tendsto :
    Tendsto (fun n => (o.state n).v) atTop (𝓝 (s.v + s.Q * value o.digit)) := by
  simpa only [o.offset_eq] using
    ((tendsto_prefix o.digit o.digit_ge_two).const_mul s.Q).const_add s.v

theorem upper_scale_tendsto : Tendsto (fun n => (o.state n).P) atTop (𝓝 0) := by
  have ha := endpoint_pos (k := k) (show 2 ≤ k by have := s.toFrame.k_ge_three; omega)
  have hw := width_pos (d := k - 1) (by have := s.toFrame.k_ge_three; omega)
  have hlim := o.scale_tendsto.div_const (endpoint k * width (k - 1))
  simp only [zero_div] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (o.state n).P_pos.le)
    (fun n => (o.state n).toFrame.upper_scale_bound (o.valid n).1)

theorem residual_tendsto : Tendsto (fun n => (o.state n).residual x) atTop (𝓝 0) := by
  have hlim := o.upper_scale_tendsto.add o.scale_tendsto
  simp only [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (o.valid n).2.1.le) (fun n => ?_)
  exact (o.valid n).2.2.trans (add_le_add (o.state n).toFrame.upperWidth_le_scale
    (o.state n).toFrame.lowerWidth_le_scale)

theorem minimum_tendsto : Tendsto (fun n => (o.state n).u + (o.state n).P * endpoint k)
    atTop (𝓝 (x - (s.v + s.Q * value o.digit))) := by
  have hlim := ((tendsto_const_nhds (x := x)).sub o.offset_tendsto).sub o.residual_tendsto
  simp only [sub_zero] at hlim
  convert hlim using 1
  funext n
  dsimp [residual]
  ring

theorem upper_limit_mem : x - (s.v + s.Q * value o.digit) ∈ s.upperCylinder := by
  apply s.upperCylinder_compact.isClosed.mem_of_tendsto o.minimum_tendsto
  exact Eventually.of_forall fun n => o.cylinder_subset n (o.state n).minimum_mem

end LowerOrbit

def ValidScene (k : ℕ) (x : ℝ) := {s : Scene k // s.Valid x}

def advanceNext {x : ℝ} (s : ValidScene k x) : ValidScene k x :=
  ⟨Classical.choose (s.val.canAdvance s.property),
    (Classical.choose_spec (s.val.canAdvance s.property)).1⟩

theorem advanceNext_move {x : ℝ} (s : ValidScene k x) :
    AdvanceLower s.val (advanceNext s).val :=
  (Classical.choose_spec (s.val.canAdvance s.property)).2

def advanceStates {x : ℝ} (s : ValidScene k x) : ℕ → ValidScene k x
  | 0 => s
  | n + 1 => advanceNext (advanceStates s n)

def lowerOrbit {x : ℝ} (s : ValidScene k x) : LowerOrbit s.val x where
  state n := (advanceStates s n).val
  initial := rfl
  valid n := (advanceStates s n).property
  step n := advanceNext_move (advanceStates s n)

def initialScene (hk : 3 ≤ k) : Scene k where
  toFrame := Frame.initial hk
  u := 0
  v := 0

theorem initialScene_valid (hk : 3 ≤ k) {x : ℝ}
    (hx : x ∈ Ioc (endpoint k) (1 + endpoint k)) : (initialScene hk).Valid x := by
  change (Frame.initial hk).Valid (x - 0 - 0 - 1 * endpoint k)
  apply Frame.initial_valid hk
  constructor <;> simp only [sub_zero, one_mul] <;> linarith [hx.1, hx.2]

theorem initialScene_cylinder (hk : 3 ≤ k) :
    (initialScene hk).upperCylinder = smallDigitSet k := by
  simp [upperCylinder, initialScene, Frame.initial, upperTail_two]

end Scene

/-- The exact interval lower inclusion, uniformly for every k at least three.
The constructed lower summand is a genuine infinite Lüroth expansion. -/
theorem interval_subset_sum_ge_three {k : ℕ} (hk : 3 ≤ k) :
    Ioc (endpoint k) (1 + endpoint k) ⊆ smallDigitSet k + largeDigitSet k := by
  intro x hx
  let s := Scene.initialScene hk
  let o : Scene.LowerOrbit s x := Scene.lowerOrbit ⟨s, Scene.initialScene_valid hk hx⟩
  have hu := o.upper_limit_mem
  have hu' : x - value o.digit ∈ smallDigitSet k := by
    change x - (0 + 1 * value o.digit) ∈ (Scene.initialScene hk).upperCylinder at hu
    rw [Scene.initialScene_cylinder] at hu
    simpa only [zero_add, one_mul] using hu
  have hv : value o.digit ∈ largeDigitSet k :=
    (mem_largeDigitSet (show 2 ≤ k by omega)).2 ⟨o.digit, o.digit_bound, rfl⟩
  exact ⟨x - value o.digit, hu', value o.digit, hv, sub_add_cancel _ _⟩

end
end GravgaardLeeUpperLower

/-!
Bridge between the ported `solved-conjectures` development and the platform's
`Prove2MeUpperLowerLurothInterval` definitions.
-/

open GravgaardLeeLargeLuroth GravgaardLeeMixedLuroth GravgaardLeeUpperLower

namespace Prove2MeUpperLowerLurothInterval

noncomputable section

/-- The ported `sourceTerm` is the same series term as the platform's summand. -/
theorem sourceTerm_eq (a : ℕ → ℕ) (i : ℕ) :
    sourceTerm a i =
      ((a i : ℝ) * ∏ j ∈ Finset.range i, ((a j : ℝ) * ((a j : ℝ) - 1)))⁻¹ := by
  simp [sourceTerm, one_div]

theorem lurothValue_eq_value (d : ℕ → ℕ) (hd : ∀ i, 2 ≤ d i) :
    lurothValue d = value d := by
  have hval : lurothValue d = ∑' i, sourceTerm d i := by
    rw [lurothValue]
    exact tsum_congr (fun i => (sourceTerm_eq d i).symm)
  rw [hval, (value_hasSum d hd).tsum_eq]

theorem upperDigitSet_eq_smallDigitSet (k : ℕ) :
    upperDigitSet k = smallDigitSet k := by
  ext x
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact mem_smallDigitSet.2
      ⟨d, hd, (lurothValue_eq_value d (fun i => (hd i).1)).symm⟩
  · rintro ⟨d, hd, hx⟩
    refine ⟨d, hd, ?_⟩
    exact (hx.unique (value_hasSum d (fun i => (hd i).1))).trans
      (Eq.symm (lurothValue_eq_value d (fun i => (hd i).1)))

theorem lowerDigitSet_eq_largeDigitSet {k : ℕ} (hk : 3 ≤ k) :
    lowerDigitSet k = largeDigitSet k := by
  ext x
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, fun i => (hd i).2, ?_⟩
    rw [lurothValue_eq_value d (fun i => (hd i).1)]
    exact value_hasSum d (fun i => (hd i).1)
  · rintro ⟨d, hd, hx⟩
    have hk2 : 2 ≤ k := by omega
    have h2 : ∀ i, 2 ≤ d i := fun i => hk2.trans (hd i)
    refine ⟨d, fun i => ⟨h2 i, hd i⟩, ?_⟩
    exact (hx.unique (value_hasSum d h2)).trans
      (lurothValue_eq_value d h2).symm

/-- The reverse inclusion for every threshold at least three. -/
theorem Ioc_subset_setSum_ge_three_port (k : ℕ) (hk : 3 ≤ k) :
    Set.Ioc (diameter k) (1 + diameter k) ⊆
      setSum (upperDigitSet k) (lowerDigitSet k) := by
  intro x hx
  have hx' : x ∈ Set.Ioc (endpoint k) (1 + endpoint k) := by
    simpa [endpoint, diameter] using hx
  obtain ⟨u, hu, v, hv, huv⟩ := interval_subset_sum_ge_three hk hx'
  subst huv
  refine ⟨u, ?_, v, ?_, rfl⟩
  · rwa [upperDigitSet_eq_smallDigitSet]
  · rwa [lowerDigitSet_eq_largeDigitSet hk]

end
end Prove2MeUpperLowerLurothInterval

/-- The platform statement: reverse inclusion for every threshold at least three. -/
theorem solution (k : ℕ) (hk : 3 ≤ k) :
    Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) :=
  Ioc_subset_setSum_ge_three_port k hk

end
