-- Prove2me | solution 1 for syracuse_record_profile_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T19:10:40.058483+00:00
-- url     : https://prove2.me/submissions/37700cc0-9a82-454b-8006-6140b1324412

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

noncomputable section


namespace RecordProfileArea

/--
`runWord m b` is the valuation word of one run. Its odd mass is `m + 1`:
there are `m` valuation-one rows and one final row of valuation `b + 1`.
-/
def runWord (m b : ℕ) : List ℕ :=
  List.replicate m 1 ++ [b + 1]

@[simp]
theorem runWord_length (m b : ℕ) : (runWord m b).length = m + 1 := by
  simp [runWord]

@[simp]
theorem runWord_sum (m b : ℕ) : (runWord m b).sum = (m + 1) + b := by
  simp [runWord]
  omega

/--
The literal prefix realization allowed in the question. `y i` is the odd state
reached after reading `w.take (i+1)` from `x0`.
-/
def RealizedAffineWord (w : List ℕ) (x0 k : ℕ) (y : ℕ → ℕ) : Prop :=
  (∀ i < w.length,
      2 ^ (w.take (i + 1)).sum * y i =
        3 ^ (i + 1) * x0 + k * syracuseAffineConstant (w.take (i + 1))) ∧
    (∀ i < w.length, Odd (y i))

/-- The terminal specialization of the row-prefix encoding for one run. -/
theorem terminal_run_realization_of_prefix (m b X k : ℕ) (y : ℕ → ℕ)
    (hreal : RealizedAffineWord (runWord m b) X k y) :
    2 ^ (runWord m b).sum * y m =
      3 ^ (runWord m b).length * X + k * syracuseAffineConstant (runWord m b) := by
  have hlast := hreal.1 m (by simp)
  rw [← runWord_length m b, List.take_length] at hlast
  exact hlast

/-- The terminal state supplied by the prefix realization is odd. -/
theorem terminal_run_state_odd (m b X k : ℕ) (y : ℕ → ℕ)
    (hreal : RealizedAffineWord (runWord m b) X k y) :
    Odd (y m) :=
  hreal.2 m (by simp)

/-!
Proof plan.

1. Compute the affine constant of a run and prove
   `C(runWord m b) + 2^(m+1) = 3^(m+1)`.
2. Substitute this in the affine realization of the run. This gives the exact
   shifted identity, hence `2^(m+1) ∣ X+k` and the two logarithmic one-run facts.
3. Define a fresh record at position `i` by quantifying over the exact finite set
   `Finset.range i` of prior positions. A recursive running maximum identifies
   this predicate with a strict increase of that maximum.
4. Charge only the immediate run entering a fresh record. Induction gives the
   envelope `recordMax + v0 ≤ δ^(number of records) * (lambda + v0)`.
5. Apply the envelope to every entry of the stretch and then specialize it to a
   realized affine run-entry sequence and to the usual centered logarithmic
   heights.
-/

theorem syracuseAffineConstant_runWord (m b : ℕ) :
    syracuseAffineConstant (runWord m b) + 2 ^ (m + 1) = 3 ^ (m + 1) := by
  induction m with
  | zero =>
      simp [runWord, syracuseAffineConstant]
  | succ m ih =>
      change
        syracuseAffineConstant (runWord (m + 1) b) + 2 ^ ((m + 1) + 1) =
          3 ^ ((m + 1) + 1)
      have htwo : 2 ^ ((m + 1) + 1) = 2 * 2 ^ (m + 1) := by
        calc
          2 ^ ((m + 1) + 1) = 2 ^ (m + 1) * 2 := Nat.pow_succ 2 (m + 1)
          _ = 2 * 2 ^ (m + 1) := by ring
      calc
        syracuseAffineConstant (runWord (m + 1) b) + 2 ^ ((m + 1) + 1) =
            3 ^ (m + 1) +
              2 * (syracuseAffineConstant (runWord m b) + 2 ^ (m + 1)) := by
                simp [runWord, List.replicate_succ, syracuseAffineConstant, htwo]
                ring
        _ = 3 ^ (m + 1) + 2 * 3 ^ (m + 1) := by rw [ih]
        _ = 3 ^ (m + 1) * 3 := by ring
        _ = 3 ^ ((m + 1) + 1) := (Nat.pow_succ 3 (m + 1)).symm

/--
Exact shifted identity for one realized `3x+k` run.

The assumed equality is precisely the usual affine realization
`2^(word.sum) X' = 3^(word.length) X + k C(word)`.
After shifting by `k`, the affine-constant correction cancels exactly.
-/
theorem shifted_run_identity (m b X X' k : ℕ)
    (hreal :
      2 ^ (runWord m b).sum * X' =
        3 ^ (runWord m b).length * X + k * syracuseAffineConstant (runWord m b)) :
    2 ^ (m + 1) * (2 ^ b * X' + k) = 3 ^ (m + 1) * (X + k) := by
  have hreal' :
      2 ^ ((m + 1) + b) * X' =
        3 ^ (m + 1) * X + k * syracuseAffineConstant (runWord m b) := by
    simpa using hreal
  have hpow : 2 ^ ((m + 1) + b) = 2 ^ (m + 1) * 2 ^ b :=
    Nat.pow_add 2 (m + 1) b
  have hC := syracuseAffineConstant_runWord m b
  calc
    2 ^ (m + 1) * (2 ^ b * X' + k) =
        2 ^ ((m + 1) + b) * X' + 2 ^ (m + 1) * k := by
          rw [hpow]
          ring
    _ = 3 ^ (m + 1) * X + k * syracuseAffineConstant (runWord m b) +
          2 ^ (m + 1) * k := by rw [hreal']
    _ = 3 ^ (m + 1) * X +
          k * (syracuseAffineConstant (runWord m b) + 2 ^ (m + 1)) := by ring
    _ = 3 ^ (m + 1) * X + k * 3 ^ (m + 1) := by rw [hC]
    _ = 3 ^ (m + 1) * (X + k) := by ring

/-- The exact shifted identity implies the divisibility used by the record proof. -/
theorem pow_two_dvd_shifted_start (m b X X' k : ℕ)
    (hreal :
      2 ^ (runWord m b).sum * X' =
        3 ^ (runWord m b).length * X + k * syracuseAffineConstant (runWord m b)) :
    2 ^ (m + 1) ∣ X + k := by
  have hd : 2 ^ (m + 1) ∣ 3 ^ (m + 1) * (X + k) :=
    Dvd.intro (2 ^ b * X' + k) (shifted_run_identity m b X X' k hreal)
  have h23 : Nat.Coprime 2 3 := by norm_num
  have hcoprime : Nat.Coprime (2 ^ (m + 1)) (3 ^ (m + 1)) :=
    (h23.pow_left (m + 1)).pow_right (m + 1)
  exact Nat.Coprime.dvd_of_dvd_mul_left hcoprime hd

/-- Divisibility plus positivity gives the elementary size form of the valuation bound. -/
theorem pow_two_le_shifted_start (m b X X' k : ℕ)
    (hreal :
      2 ^ (runWord m b).sum * X' =
        3 ^ (runWord m b).length * X + k * syracuseAffineConstant (runWord m b))
    (hpos : 0 < X + k) :
    2 ^ (m + 1) ≤ X + k :=
  Nat.le_of_dvd hpos (pow_two_dvd_shifted_start m b X X' k hreal)

/-- Multiplicative one-run growth after shifting by `k`. -/
theorem shifted_run_growth_nat (m b X X' k : ℕ)
    (hreal :
      2 ^ (runWord m b).sum * X' =
        3 ^ (runWord m b).length * X + k * syracuseAffineConstant (runWord m b)) :
    2 ^ (m + 1) * (X' + k) ≤ 3 ^ (m + 1) * (X + k) := by
  have hone : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hx : X' ≤ 2 ^ b * X' := by
    calc
      X' = 1 * X' := by simp
      _ ≤ 2 ^ b * X' := Nat.mul_le_mul_right X' hone
  calc
    2 ^ (m + 1) * (X' + k) ≤
        2 ^ (m + 1) * (2 ^ b * X' + k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hx k)
    _ = 3 ^ (m + 1) * (X + k) := shifted_run_identity m b X X' k hreal

/-- `2^(m+1) ∣ X+k` implies `m+1 ≤ log₂(X+k)`. -/
theorem run_entry_log_bound (m b X X' k : ℕ)
    (hreal :
      2 ^ (runWord m b).sum * X' =
        3 ^ (runWord m b).length * X + k * syracuseAffineConstant (runWord m b))
    (hpos : 0 < X + k) :
    ((m + 1 : ℕ) : ℝ) ≤ Real.logb (2 : ℝ) (((X + k : ℕ) : ℝ)) := by
  have hnat := pow_two_le_shifted_start m b X X' k hreal hpos
  have hcast : (2 : ℝ) ^ (m + 1) ≤ ((X + k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hlog :=
    Real.logb_le_logb_of_le (b := (2 : ℝ))
      (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ (m + 1)) hcast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  simpa using hlog

/--
Logarithmic one-run growth:
`log₂(X'+k) - log₂(X+k) ≤ (log₂ 3 - 1)(m+1)`.
-/
theorem shifted_run_log_growth (m b X X' k : ℕ)
    (hreal :
      2 ^ (runWord m b).sum * X' =
        3 ^ (runWord m b).length * X + k * syracuseAffineConstant (runWord m b))
    (hpos : 0 < X + k) (hpos' : 0 < X' + k) :
    Real.logb (2 : ℝ) (((X' + k : ℕ) : ℝ)) -
        Real.logb (2 : ℝ) (((X + k : ℕ) : ℝ)) ≤
      (Real.logb (2 : ℝ) (3 : ℝ) - 1) * ((m + 1 : ℕ) : ℝ) := by
  have hnat := shifted_run_growth_nat m b X X' k hreal
  have hcast :
      (2 : ℝ) ^ (m + 1) * (((X' + k : ℕ) : ℝ)) ≤
        (3 : ℝ) ^ (m + 1) * (((X + k : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  have hXpos : (0 : ℝ) < (((X + k : ℕ) : ℝ)) := by exact_mod_cast hpos
  have hXpos' : (0 : ℝ) < (((X' + k : ℕ) : ℝ)) := by exact_mod_cast hpos'
  have hleftpos :
      0 < (2 : ℝ) ^ (m + 1) * (((X' + k : ℕ) : ℝ)) :=
    mul_pos (pow_pos (by norm_num) _) hXpos'
  have hlog :=
    Real.logb_le_logb_of_le (b := (2 : ℝ))
      (by norm_num : (1 : ℝ) < 2) hleftpos hcast
  have hleft :
      Real.logb (2 : ℝ)
          ((2 : ℝ) ^ (m + 1) * (((X' + k : ℕ) : ℝ))) =
        ((m + 1 : ℕ) : ℝ) +
          Real.logb (2 : ℝ) (((X' + k : ℕ) : ℝ)) := by
    rw [Real.logb_mul (b := (2 : ℝ))
          (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) hXpos'.ne',
      Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hright :
      Real.logb (2 : ℝ)
          ((3 : ℝ) ^ (m + 1) * (((X + k : ℕ) : ℝ))) =
        ((m + 1 : ℕ) : ℝ) * Real.logb (2 : ℝ) (3 : ℝ) +
          Real.logb (2 : ℝ) (((X + k : ℕ) : ℝ)) := by
    rw [Real.logb_mul (b := (2 : ℝ))
          (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)) hXpos.ne',
      Real.logb_pow]
  rw [hleft, hright] at hlog
  nlinarith

/-- Adding the base height to a centered logarithmic height recovers the absolute height. -/
theorem logb_add_ratio (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    Real.logb (2 : ℝ) (B : ℝ) +
        Real.logb (2 : ℝ) ((A : ℝ) / (B : ℝ)) =
      Real.logb (2 : ℝ) (A : ℝ) := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rw [Real.logb_div hApos.ne' hBpos.ne']
  ring

/-! ### Exact finite fresh-record count -/

/--
Position `i` denotes the entry `H (i+1)`. It is fresh exactly when it is above
`lambda` and above every prior entry indexed by the finite set `Finset.range i`.
In particular the first entry uses the empty set of prior indices.
-/
def IsFreshRecord (H : ℕ → ℝ) (lambda : ℝ) (i : ℕ) : Prop :=
  lambda < H (i + 1) ∧
    ∀ j ∈ Finset.range i, H (j + 1) < H (i + 1)

instance (H : ℕ → ℝ) (lambda : ℝ) : DecidablePred (IsFreshRecord H lambda) :=
  fun i => by unfold IsFreshRecord; infer_instance

/-- The literal finite set of fresh-record indices among the first `n` entries. -/
def freshRecordSet (H : ℕ → ℝ) (lambda : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (IsFreshRecord H lambda)

/-- The number of fresh records among `H 1, ..., H n`. -/
def freshRecordCount (H : ℕ → ℝ) (lambda : ℝ) (n : ℕ) : ℕ :=
  (freshRecordSet H lambda n).card

/-- Running maximum of `lambda, H 1, ..., H n`. -/
def recordMax (H : ℕ → ℝ) (lambda : ℝ) : ℕ → ℝ
  | 0 => lambda
  | n + 1 => max (recordMax H lambda n) (H (n + 1))

theorem freshRecordCount_succ (H : ℕ → ℝ) (lambda : ℝ) (n : ℕ) :
    freshRecordCount H lambda (n + 1) =
      if IsFreshRecord H lambda n then freshRecordCount H lambda n + 1
      else freshRecordCount H lambda n := by
  by_cases h : IsFreshRecord H lambda n
  · simp [freshRecordCount, freshRecordSet, Finset.range_add_one, Finset.filter_insert, h]
  · simp [freshRecordCount, freshRecordSet, Finset.range_add_one, Finset.filter_insert, h]

/-- Characterization of the running maximum by the exact set of previous indices. -/
theorem recordMax_lt_iff (H : ℕ → ℝ) (lambda z : ℝ) (n : ℕ) :
    recordMax H lambda n < z ↔
      lambda < z ∧ ∀ j ∈ Finset.range n, H (j + 1) < z := by
  induction n with
  | zero =>
      simp [recordMax]
  | succ n ih =>
      rw [recordMax, max_lt_iff, ih]
      constructor
      · rintro ⟨⟨hlambda, hprior⟩, hn⟩
        refine ⟨hlambda, ?_⟩
        intro j hj
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        by_cases hjn : j < n
        · exact hprior j (Finset.mem_range.mpr hjn)
        · have hjeq : j = n := by omega
          subst j
          exact hn
      · rintro ⟨hlambda, hall⟩
        refine ⟨⟨hlambda, ?_⟩, ?_⟩
        · intro j hj
          apply hall j
          apply Finset.mem_range.mpr
          have := Finset.mem_range.mp hj
          omega
        · apply hall n
          exact Finset.mem_range.mpr (by omega)

/-- A fresh record is exactly a strict increase of the running maximum. -/
theorem isFreshRecord_iff (H : ℕ → ℝ) (lambda : ℝ) (i : ℕ) :
    IsFreshRecord H lambda i ↔ recordMax H lambda i < H (i + 1) := by
  simpa [IsFreshRecord] using
    (recordMax_lt_iff H lambda (H (i + 1)) i).symm

/-- Every one of the first `n` entries is below the running maximum. -/
theorem height_le_recordMax (H : ℕ → ℝ) (lambda : ℝ) {i n : ℕ} (hi : i < n) :
    H (i + 1) ≤ recordMax H lambda n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [recordMax]
      by_cases hin : i < n
      · exact (ih hin).trans (le_max_left _ _)
      · have hieq : i = n := by omega
        subst i
        exact le_max_right _ _

/-- The source `H n` of the next run is also below the current running maximum. -/
theorem source_le_recordMax (H : ℕ → ℝ) (lambda : ℝ)
    (hboundary : H 0 ≤ lambda) (n : ℕ) :
    H n ≤ recordMax H lambda n := by
  cases n with
  | zero =>
      simpa [recordMax] using hboundary
  | succ n =>
      simp [recordMax]

/-- Powers of a real number at least one are at least one. -/
theorem one_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ x ^ n :=
  one_le_pow₀ hx

/-- Monotonicity in the natural exponent for a real base at least one. -/
theorem pow_le_pow_nat_of_one_le {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (hmn : m ≤ n) :
    x ^ m ≤ x ^ n := by
  exact pow_le_pow_right₀ hx hmn

/--
The deterministic record envelope. Only the immediate transition entering a new
record is charged; arbitrarily many nonrecord transitions may occur in between.
-/
theorem recordMax_envelope (H : ℕ → ℝ) (lambda v0 delta : ℝ)
    (hdelta : 1 ≤ delta)
    (hboundary : H 0 ≤ lambda)
    (hstep : ∀ i, H (i + 1) + v0 ≤ delta * (H i + v0))
    (n : ℕ) :
    recordMax H lambda n + v0 ≤
      delta ^ freshRecordCount H lambda n * (lambda + v0) := by
  induction n with
  | zero =>
      simp [recordMax, freshRecordCount, freshRecordSet]
  | succ n ih =>
      have hdelta0 : 0 ≤ delta := le_trans (by norm_num) hdelta
      by_cases hfresh : IsFreshRecord H lambda n
      · have hnew : recordMax H lambda n < H (n + 1) :=
          (isFreshRecord_iff H lambda n).mp hfresh
        have hsource : H n ≤ recordMax H lambda n :=
          source_le_recordMax H lambda hboundary n
        rw [recordMax, max_eq_right hnew.le, freshRecordCount_succ, if_pos hfresh]
        calc
          H (n + 1) + v0 ≤ delta * (H n + v0) := hstep n
          _ ≤ delta * (recordMax H lambda n + v0) :=
            mul_le_mul_of_nonneg_left (by linarith) hdelta0
          _ ≤ delta *
                (delta ^ freshRecordCount H lambda n * (lambda + v0)) :=
            mul_le_mul_of_nonneg_left ih hdelta0
          _ = delta ^ (freshRecordCount H lambda n + 1) * (lambda + v0) := by
            rw [pow_succ]
            ring
      · have hnot : ¬ recordMax H lambda n < H (n + 1) := by
          intro hlt
          exact hfresh ((isFreshRecord_iff H lambda n).mpr hlt)
        have hle : H (n + 1) ≤ recordMax H lambda n := le_of_not_gt hnot
        rw [recordMax, max_eq_left hle, freshRecordCount_succ, if_neg hfresh]
        exact ih

/-- Combine the two audited one-run facts into the shifted recurrence. -/
theorem local_shifted_recurrence (H : ℕ → ℝ) (a : ℕ → ℕ) (v0 delta : ℝ)
    (hdelta : 1 ≤ delta)
    (hvaluation : ∀ i, ((a i : ℕ) : ℝ) ≤ v0 + H i)
    (hgrowth : ∀ i, H (i + 1) - H i ≤ (delta - 1) * ((a i : ℕ) : ℝ)) :
    ∀ i, H (i + 1) + v0 ≤ delta * (H i + v0) := by
  intro i
  have hcoeff : 0 ≤ delta - 1 := sub_nonneg.mpr hdelta
  have hmul := mul_le_mul_of_nonneg_left (hvaluation i) hcoeff
  nlinarith [hgrowth i, hmul]

/--
Abstract pointwise record-profile lemma.

`freshRecordCount H lambda n ≤ R` is literally the assertion that the finite set
of fresh-record indices among `H 1, ..., H n` has cardinality at most `R`.
-/
theorem record_profile_pointwise
    (H : ℕ → ℝ) (a : ℕ → ℕ) (lambda v0 delta : ℝ) (n R : ℕ)
    (hdelta : 1 ≤ delta)
    (hbase : 0 ≤ lambda + v0)
    (hboundary : H 0 ≤ lambda)
    (hvaluation : ∀ i, ((a i : ℕ) : ℝ) ≤ v0 + H i)
    (hgrowth : ∀ i, H (i + 1) - H i ≤ (delta - 1) * ((a i : ℕ) : ℝ))
    (hrecords : freshRecordCount H lambda n ≤ R)
    {i : ℕ} (hi : i < n) :
    H (i + 1) ≤ lambda + (delta ^ R - 1) * (lambda + v0) := by
  have hstep := local_shifted_recurrence H a v0 delta hdelta hvaluation hgrowth
  have hentry : H (i + 1) ≤ recordMax H lambda n :=
    height_le_recordMax H lambda hi
  have henvelope := recordMax_envelope H lambda v0 delta hdelta hboundary hstep n
  have hpow : delta ^ freshRecordCount H lambda n ≤ delta ^ R :=
    pow_le_pow_nat_of_one_le hdelta hrecords
  have hmul :
      delta ^ freshRecordCount H lambda n * (lambda + v0) ≤
        delta ^ R * (lambda + v0) :=
    mul_le_mul_of_nonneg_right hpow hbase
  have hshifted : H (i + 1) + v0 ≤ delta ^ R * (lambda + v0) := by
    calc
      H (i + 1) + v0 ≤ recordMax H lambda n + v0 :=
        by linarith
      _ ≤ delta ^ freshRecordCount H lambda n * (lambda + v0) := henvelope
      _ ≤ delta ^ R * (lambda + v0) := hmul
  calc
    H (i + 1) ≤ delta ^ R * (lambda + v0) - v0 := by linarith
    _ = lambda + (delta ^ R - 1) * (lambda + v0) := by ring

/-! ### Realized affine arc -/

/--
Pointwise record-profile bound for a realized sequence of run entries.

For run `j`, `m j + 1` is its odd mass. `hreal j` is the published affine
realization of the finite run word. The valuation and growth hypotheses of the
abstract theorem are derived, not assumed.
-/
theorem realized_record_profile_pointwise
    (X m b : ℕ → ℕ) (k : ℕ)
    (H : ℕ → ℝ) (lambda v0 : ℝ) (n R : ℕ)
    (hpos : ∀ j, 0 < X j + k)
    (hreal : ∀ j,
      2 ^ (runWord (m j) (b j)).sum * X (j + 1) =
        3 ^ (runWord (m j) (b j)).length * X j +
          k * syracuseAffineConstant (runWord (m j) (b j)))
    (hheight : ∀ j,
      v0 + H j = Real.logb (2 : ℝ) (((X j + k : ℕ) : ℝ)))
    (hbase : 0 ≤ lambda + v0)
    (hboundary : H 0 ≤ lambda)
    (hrecords : freshRecordCount H lambda n ≤ R)
    {i : ℕ} (hi : i < n) :
    H (i + 1) ≤
      lambda + ((Real.logb (2 : ℝ) (3 : ℝ)) ^ R - 1) * (lambda + v0) := by
  have hdelta : (1 : ℝ) ≤ Real.logb (2 : ℝ) (3 : ℝ) := by
    have h :=
      Real.logb_le_logb_of_le (b := (2 : ℝ))
        (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≤ 3)
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    exact h
  have hvaluation :
      ∀ j, ((m j + 1 : ℕ) : ℝ) ≤ v0 + H j := by
    intro j
    calc
      ((m j + 1 : ℕ) : ℝ) ≤
          Real.logb (2 : ℝ) (((X j + k : ℕ) : ℝ)) :=
        run_entry_log_bound (m j) (b j) (X j) (X (j + 1)) k
          (hreal j) (hpos j)
      _ = v0 + H j := (hheight j).symm
  have hgrowth :
      ∀ j, H (j + 1) - H j ≤
        (Real.logb (2 : ℝ) (3 : ℝ) - 1) * ((m j + 1 : ℕ) : ℝ) := by
    intro j
    calc
      H (j + 1) - H j =
          (v0 + H (j + 1)) - (v0 + H j) := by ring
      _ = Real.logb (2 : ℝ) (((X (j + 1) + k : ℕ) : ℝ)) -
            Real.logb (2 : ℝ) (((X j + k : ℕ) : ℝ)) := by
        rw [hheight (j + 1), hheight j]
      _ ≤ (Real.logb (2 : ℝ) (3 : ℝ) - 1) * ((m j + 1 : ℕ) : ℝ) :=
        shifted_run_log_growth (m j) (b j) (X j) (X (j + 1)) k
          (hreal j) (hpos j) (hpos (j + 1))
  exact record_profile_pointwise
    (H := H) (a := fun j => m j + 1)
    (lambda := lambda) (v0 := v0)
    (delta := Real.logb (2 : ℝ) (3 : ℝ))
    (n := n) (R := R) (i := i)
    hdelta hbase hboundary hvaluation hgrowth hrecords hi

/-- The usual centered shifted height `log₂((X+k)/(M+k))`. -/
def shiftedHeight (X M k : ℕ) : ℝ :=
  Real.logb (2 : ℝ)
    ((((X + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ)))

/--
Centered-height version matching the notation of the record-profile paper.
The fact that `M` is the global minimum is not needed for this local pointwise
lemma; only positivity and the boundary-height hypothesis are used.
-/
theorem realized_centered_record_profile_pointwise_aux
    (X m b : ℕ → ℕ) (M k : ℕ)
    (lambda : ℝ) (n R : ℕ)
    (hpos : ∀ j, 0 < X j + k)
    (hMpos : 0 < M + k)
    (hreal : ∀ j,
      2 ^ (runWord (m j) (b j)).sum * X (j + 1) =
        3 ^ (runWord (m j) (b j)).length * X j +
          k * syracuseAffineConstant (runWord (m j) (b j)))
    (hlambda : 0 ≤ lambda)
    (hboundary : shiftedHeight (X 0) M k ≤ lambda)
    (hrecords :
      freshRecordCount (fun j => shiftedHeight (X j) M k) lambda n ≤ R)
    {i : ℕ} (hi : i < n) :
    shiftedHeight (X (i + 1)) M k ≤
      lambda + ((Real.logb (2 : ℝ) (3 : ℝ)) ^ R - 1) *
        (lambda + Real.logb (2 : ℝ) (((M + k : ℕ) : ℝ))) := by
  have hheight : ∀ j,
      Real.logb (2 : ℝ) (((M + k : ℕ) : ℝ)) + shiftedHeight (X j) M k =
        Real.logb (2 : ℝ) (((X j + k : ℕ) : ℝ)) := by
    intro j
    simpa [shiftedHeight] using
      logb_add_ratio (X j + k) (M + k) (hpos j) hMpos
  have hMoneNat : 1 ≤ M + k := by omega
  have hMoneReal : (1 : ℝ) ≤ (((M + k : ℕ) : ℝ)) := by
    exact_mod_cast hMoneNat
  have hv0 : 0 ≤ Real.logb (2 : ℝ) (((M + k : ℕ) : ℝ)) :=
    Real.logb_nonneg (b := (2 : ℝ))
      (by norm_num : (1 : ℝ) < 2) hMoneReal
  have hbase :
      0 ≤ lambda + Real.logb (2 : ℝ) (((M + k : ℕ) : ℝ)) :=
    add_nonneg hlambda hv0
  simpa using
    (realized_record_profile_pointwise
      (X := X) (m := m) (b := b) (k := k)
      (H := fun j => shiftedHeight (X j) M k)
      (lambda := lambda)
      (v0 := Real.logb (2 : ℝ) (((M + k : ℕ) : ℝ)))
      (n := n) (R := R) (i := i)
      hpos hreal hheight hbase hboundary hrecords hi)

end RecordProfileArea

open RecordProfileArea in
/--
Main theorem (self-contained statement; only Mathlib and `syracuseAffineConstant`).

`X j` are the odd run-entry states of a `3x+k` orbit, `m j + 1` is the odd mass of run `j`
and `b j + 1` its final valuation, so the run word is `replicate (m j) 1 ++ [b j + 1]`.
`hreal` is the affine realization of that word.  The centered height of `X j` is
`log₂((X j + k)/(M + k))`.  A fresh record among the first `n` entries is an index `i < n`
whose entry `H (i+1)` exceeds `lambda` and all earlier entries `H (j+1)`, `j < i`; there are
at most `R` of them.  Then every entry `H (i+1)`, `i < n`, is at most
`lambda + (log₂ 3 ^ R - 1) * (lambda + log₂ (M+k))`.
-/
theorem solution
    (X m b : ℕ → ℕ) (M k : ℕ) (lambda : ℝ) (n R : ℕ)
    (hpos : ∀ j, 0 < X j + k)
    (hMpos : 0 < M + k)
    (hreal : ∀ j,
      2 ^ (List.replicate (m j) 1 ++ [b j + 1]).sum * X (j + 1) =
        3 ^ (List.replicate (m j) 1 ++ [b j + 1]).length * X j +
          k * syracuseAffineConstant (List.replicate (m j) 1 ++ [b j + 1]))
    (hlambda : 0 ≤ lambda)
    (hboundary :
      Real.logb (2 : ℝ) ((((X 0 + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))) ≤ lambda)
    (hrecords :
      ((Finset.range n).filter (fun i =>
        lambda < Real.logb (2 : ℝ) ((((X (i + 1) + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))) ∧
          ∀ j ∈ Finset.range i,
            Real.logb (2 : ℝ) ((((X (j + 1) + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))) <
              Real.logb (2 : ℝ) ((((X (i + 1) + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))))).card
        ≤ R)
    {i : ℕ} (hi : i < n) :
    Real.logb (2 : ℝ) ((((X (i + 1) + k : ℕ) : ℝ)) / (((M + k : ℕ) : ℝ))) ≤
      lambda + ((Real.logb (2 : ℝ) (3 : ℝ)) ^ R - 1) *
        (lambda + Real.logb (2 : ℝ) (((M + k : ℕ) : ℝ))) :=
  RecordProfileArea.realized_centered_record_profile_pointwise_aux X m b M k lambda n R hpos hMpos hreal
    hlambda hboundary hrecords hi
