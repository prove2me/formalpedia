-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.online_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:51:09.980485+00:00
-- url     : https://prove2.me/submissions/8a5a4ce5-ad57-45fc-b80b-553488f52166

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_97.hex_18.Thm_OnlineRealSampling_Exact_proposition_5_4

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.F11

lemma bind_val {α β : Type} (x : Charged α) (f : α → Charged β) : (x >>= f).val = (f x.val).val := rfl
lemma pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl
lemma bitLengthZ_val (A : ℤ) : (bitLengthZ A).val = bitLen A := rfl
lemma leZ_val (w : ℕ) (A B : ℤ) : (leZ w A B).val = decide (A ≤ B) := rfl
lemma shlZ_val (w : ℕ) (A : ℤ) (k : ℕ) : (shlZ w A k).val = A * 2 ^ k := rfl

lemma clr_one (w N : ℕ) (hN : 3 ≤ N) : (ceilLog2Ratio w (N : ℤ) 1).val = (Nat.clog 2 N : ℤ) := by
  have h1 : bitLen (1 : ℤ) = 1 := by decide
  have hA : bitLen (N : ℤ) = Nat.size N := by simp [bitLen]
  set a := Nat.size N with ha
  have hlt : N < 2 ^ a := Nat.lt_size_self N
  have ha2 : 2 ≤ a := by
    rw [ha]; exact (Nat.lt_size).2 (by omega)
  have hge : 2 ^ (a - 1) ≤ N := (Nat.lt_size).1 (by omega)
  have et : ((a : ℤ) - 1).toNat = a - 1 := by omega
  simp only [ceilLog2Ratio, bind_val, bitLengthZ_val, h1, hA]
  split
  swap
  · rename_i h0; exfalso; push_cast at h0; omega
  show (if decide ((N:ℤ) ≤ 1 * 2 ^ ((a:ℤ) - 1).toNat) = true then (a:ℤ) - 1 else (a:ℤ) - 1 + 1) = _
  rw [et]
  by_cases hc : N ≤ 2 ^ (a - 1)
  · have : decide ((N : ℤ) ≤ 1 * 2 ^ (a - 1)) = true := by
      simp only [one_mul, decide_eq_true_eq]; exact_mod_cast hc
    rw [this, if_pos rfl]
    have hcl : Nat.clog 2 N = a - 1 := by
      apply le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).2 hc)
      by_contra hh
      push Not at hh
      have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num) (x := N) (y := a - 2)).1 (by omega)
      have : 2 ^ (a - 2) < 2 ^ (a - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rw [hcl]; omega
  · have : decide ((N : ℤ) ≤ 1 * 2 ^ (a - 1)) = false := by
      simp only [one_mul, decide_eq_false_iff_not, not_le]; exact_mod_cast (not_le.1 hc)
    rw [this]
    simp only [Bool.false_eq_true, if_false]
    have hcl : Nat.clog 2 N = a := by
      apply le_antisymm ((Nat.clog_le_iff_le_pow (by norm_num)).2 hlt.le)
      by_contra hh
      push Not at hh
      have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num) (x := N) (y := a - 1)).1 (by omega)
      exact hc this
    rw [hcl]; omega

lemma schedule_val (w : ℕ) (ε : ℝ) (p : PState) : (schedule w ε p).val =
    if ε * (p.t : ℝ) < 0.1 then (p.t + 1, Dval (p.t + 1)) else (p.t, p.Δ) := by
  unfold schedule
  split_ifs with h
  · have hc := clr_one w (p.t + 1 + 2) (by omega)
    show ((((p.t : ℤ) + 1).toNat, (5000 * ((p.t : ℤ) + 1) * (ceilLog2Ratio w ((p.t : ℤ) + 1 + 2) 1).val).toNat)) = _
    have : ((p.t : ℤ) + 1 + 2) = ((p.t + 1 + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, hc]
    simp only [Dval, Prod.mk.injEq]
    constructor
    · omega
    · have : (5000 * ((p.t : ℤ) + 1) * (Nat.clog 2 (p.t + 1 + 2) : ℤ)) =
          ((5000 * (p.t + 1) * Nat.clog 2 (p.t + 1 + 2) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
  · rfl


lemma tSched_mono (ε : ℝ) : Monotone (tSched ε) :=
  monotone_nat_of_le_succ (fun n => by simp only [tSched]; split_ifs <;> omega)

lemma Dval_mono : Monotone Dval := fun a b h => by
  unfold Dval
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.clog_mono_right 2 (by omega))

lemma deltaSched_mono (ε : ℝ) : Monotone (deltaSched ε) := Dval_mono.comp (tSched_mono ε)

lemma one_le_deltaSched_one (ε : ℝ) : 1 ≤ deltaSched ε 1 := by
  have h1 : tSched ε 1 = 1 := by norm_num [tSched]
  unfold deltaSched; rw [h1]; unfold Dval
  have := Nat.clog_pos (b := 2) (n := 1 + 2) (by norm_num) (by norm_num)
  nlinarith

lemma sched_n (w : ℕ) (ε : ℝ) (n : ℕ) (p : PState) (ht : p.t = tSched ε n)
    (hΔ : p.Δ = deltaSched ε n) :
    (schedule w ε p).val = (tSched ε (n + 1), deltaSched ε (n + 1)) := by
  rw [schedule_val, ht, hΔ]
  simp only [tSched, deltaSched]
  split_ifs <;> rfl

/-- The record produced by an iteration from a halted Sample call. -/
noncomputable def recOf (w : ℕ) (ε : ℝ) (p : PState) (out : SampleOut) : IterRecord :=
  let pre := schedule w ε p
  let after : PState := ⟨pre.val.1, pre.val.2, out.Z', out.M'⟩
  { X := out.X, sample := out, after := after,
    usage :=
      { bits := out.usage.bits
        time := out.usage.time + pre.led.time + 1
        calls := out.usage.calls
        ops := out.usage.ops + pre.led.ops
        maxBits := max out.usage.maxBits pre.led.maxBits
        space := out.usage.space + bitLen after.t + bitLen after.Δ + pre.led.maxBits } }

lemma iteration_eq (w : ℕ) (ε : ℝ) (O : OracleAccess) (p : PState) (ω : ℕ → Bool) :
    iteration w ε O p ω = (sampleRun w O p.Z p.M (schedule w ε p).val.2 ω).map (recOf w ε p) := by
  unfold iteration
  dsimp only
  split <;> rename_i h <;> rw [h] <;> rfl

end OnlineRealSampling.Exact.F11

open OnlineRealSampling.Exact OnlineRealSampling.Exact.F11

theorem solution (w : ℕ) (ε : ℝ) (orc : List ℕ → CDFOracle) (hv : ∀ h, (orc h).Valid)
    (ω : ℕ → Bool) (n : ℕ) (st : OnlineState)
    (h : onlineRun w ε (fun h => (orc h).toOracleAccess) ω n = some st) :
    st.ps.t = tSched ε n ∧ st.ps.Δ = deltaSched ε n ∧ st.ps.Z < st.ps.M ∧
      st.ps.M ≤ deltaSched ε (n + 1) ∧ (1 ≤ n → st.ps.M ≤ deltaSched ε n) ∧
      st.recs.length = n ∧ (∀ r ∈ st.recs.getLast?, r.after = st.ps) := by
  induction n generalizing st with
  | zero =>
    simp only [onlineRun, Option.some.injEq] at h
    subst h
    refine ⟨rfl, by simp [deltaSched, Dval, tSched, PState.init], by simp [PState.init],
      one_le_deltaSched_one ε, by omega, rfl, by simp⟩
  | succ n ih =>
    simp only [onlineRun] at h
    rcases h1 : onlineRun w ε (fun h => (orc h).toOracleAccess) ω n with _ | st0
    · rw [h1] at h; simp at h
    · rw [h1] at h
      simp only at h
      obtain ⟨ht, hΔ, hZ, hM, -, hlen, -⟩ := ih st0 h1
      rw [iteration_eq] at h
      have hs := sched_n w ε n st0.ps ht hΔ
      rcases h3 : sampleRun w (orc (st0.recs.map (·.X))).toOracleAccess st0.ps.Z st0.ps.M
          (schedule w ε st0.ps).val.2 (fun j => ω (st0.pos + j)) with _ | out
      · rw [h3] at h; simp at h
      · rw [h3] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rw [hs] at h3
        have h54 := (OnlineRealSampling.Exact.proposition_5_4 w (orc (st0.recs.map (·.X)))
          (hv _) st0.ps.M (deltaSched ε (n + 1)) (by omega) hM).1 st0.ps.Z hZ _ out h3
        have hmono := deltaSched_mono ε (show n + 1 ≤ n + 1 + 1 by omega)
        refine ⟨by simp [recOf, hs], by simp [recOf, hs], by simpa [recOf] using h54.1,
          by simpa [recOf] using le_trans h54.2 hmono, fun _ => by simpa [recOf] using h54.2,
          by simp [hlen], ?_⟩
        intro r hr
        simp at hr
        subst hr
        simp [recOf, hs]
