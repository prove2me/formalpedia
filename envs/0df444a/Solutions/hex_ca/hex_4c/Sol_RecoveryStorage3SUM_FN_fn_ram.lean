-- Prove2me | solution 1 for RecoveryStorage3SUM.FN.fn_ram
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:39:41.545417+00:00
-- url     : https://prove2.me/submissions/01ae4629-9ef9-4c11-811b-800aa19c1f06

import Mathlib
import Theorems.hex_b3.hex_89.Thm_RecoveryStorage3SUM_FN_fn_prep
import Theorems.hex_0d.hex_4e.Thm_RecoveryStorage3SUM_FN_fn_query

set_option autoImplicit false

namespace RS3_FNRAM
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN

lemma oexec_mono {w : ℕ} (N : ℕ) (f : ℕ → ℕ) (P : List OInstr) (ω : Coins) :
    ∀ (t pc c : ℕ) (m m' : ℤ → BitVec w), oexec N f P ω t pc c m = some m' →
      ∀ t', t ≤ t' → oexec N f P ω t' pc c m = some m' := by
  intro t
  induction t with
  | zero => intro pc c m m' h; simp [oexec] at h
  | succ t ih =>
    intro pc c m m' h t' ht'
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    have ht : t ≤ t'' := by omega
    simp only [oexec] at h ⊢
    revert h
    cases P.getD pc (.base .halt) with
    | eval i j => intro h; exact ih _ _ _ _ h _ ht
    | base I => cases I <;> intro h <;> first | exact h | exact ih _ _ _ _ h _ ht

lemma draw_lt (u : unitInterval) (m : ℕ) (hm : 0 < m) : draw u m < m := by
  unfold draw; omega

lemma log_ge_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log ((N : ℝ) + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma pow_mono_log (N : ℕ) (hN : 1 ≤ N) {e e' : ℕ} (h : e ≤ e') :
    Real.log ((N : ℝ) + 2) ^ e ≤ Real.log ((N : ℝ) + 2) ^ e' :=
  pow_le_pow_right₀ (log_ge_one N hN) h

end RS3_FNRAM

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem solution (D : ℕ) (hD : 1 ≤ D) :
    ∃ (b e : ℕ) (C : ℝ) (P Q : List OInstr), 0 < b ∧ 0 < C ∧ OCoinFree Q ∧
      ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
        let w := wordWidth b N
        let S : ℝ := C * Real.log ((N : ℝ) + 2) ^ e *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))
        let TP : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + S)⌉₊
        let TQ : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * (T : ℝ)⌉₊
        ∀ ω : Coins, ∃ mP, oexec N f P ω TP 0 0 (loadWords w [(N : ℤ), (T : ℤ)]) = some mP ∧
          (storedLength mP : ℝ) ≤ S ∧
          ∀ y < N, ∀ ω' : Coins, ∃ m,
            oexec N f Q ω' TQ 0 0 (queryMemory w mP [(y : ℤ)]) = some m ∧
              decodeAnswer m = RecoveryStorage3SUM.FN.fnQuery N T D f
                (fun i => draw (ω i) (RecoveryStorage3SUM.FN.params N T D f).P) y := by
  obtain ⟨bq, eq, Cq, Q, hCq, hQ, hq⟩ := RecoveryStorage3SUM.FN.fn_query D hD
  obtain ⟨bp, hp⟩ := RecoveryStorage3SUM.FN.fn_prep D hD
  set b := max bp (max bq 1) with hb
  obtain ⟨ep, Cp, P, hCp, hpr⟩ := hp b (le_max_left _ _)
  refine ⟨b, ep + eq, Cp + Cq, P, Q, by omega, by linarith, hQ, ?_⟩
  intro N T f hN hT hTN hf
  simp only
  intro ω
  have hL := RS3_FNRAM.log_ge_one N hN
  have hLp : 0 ≤ Real.log ((N : ℝ) + 2) := by linarith
  have hsq : 0 ≤ Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) := Real.sqrt_nonneg _
  have hle1 : Real.log ((N : ℝ) + 2) ^ ep ≤ Real.log ((N : ℝ) + 2) ^ (ep + eq) :=
    RS3_FNRAM.pow_mono_log N hN (by omega)
  have hle2 : Real.log ((N : ℝ) + 2) ^ eq ≤ Real.log ((N : ℝ) + 2) ^ (ep + eq) :=
    RS3_FNRAM.pow_mono_log N hN (by omega)
  have hpos1 : 0 ≤ Real.log ((N : ℝ) + 2) ^ ep := pow_nonneg hLp _
  have hpos2 : 0 ≤ Real.log ((N : ℝ) + 2) ^ eq := pow_nonneg hLp _
  have hS : Cp * Real.log ((N : ℝ) + 2) ^ ep * Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) ≤
      (Cp + Cq) * Real.log ((N : ℝ) + 2) ^ (ep + eq) *
        Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ hsq
    calc Cp * Real.log ((N : ℝ) + 2) ^ ep ≤ Cp * Real.log ((N : ℝ) + 2) ^ (ep + eq) :=
          mul_le_mul_of_nonneg_left hle1 hCp.le
      _ ≤ (Cp + Cq) * Real.log ((N : ℝ) + 2) ^ (ep + eq) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (le_trans hpos1 hle1)
  obtain ⟨mP, h1, h2, h3⟩ := hpr N T f hN hT hTN hf ω
  refine ⟨mP, ?_, le_trans h2 hS, ?_⟩
  · apply RS3_FNRAM.oexec_mono N f P ω _ 0 0 _ _ h1
    apply Nat.ceil_le_ceil
    have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hSp : 0 ≤ Cp * Real.log ((N : ℝ) + 2) ^ ep *
        Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)) :=
      mul_nonneg (mul_nonneg hCp.le hpos1) hsq
    calc Cp * Real.log ((N : ℝ) + 2) ^ ep * ((N : ℝ) + Cp * Real.log ((N : ℝ) + 2) ^ ep *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)))
        ≤ Cp * Real.log ((N : ℝ) + 2) ^ ep * ((N : ℝ) + (Cp + Cq) * Real.log ((N : ℝ) + 2) ^ (ep + eq) *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCp.le hpos1)
      _ ≤ (Cp + Cq) * Real.log ((N : ℝ) + 2) ^ (ep + eq) * ((N : ℝ) + (Cp + Cq) *
          Real.log ((N : ℝ) + 2) ^ (ep + eq) *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          calc Cp * Real.log ((N : ℝ) + 2) ^ ep ≤ Cp * Real.log ((N : ℝ) + 2) ^ (ep + eq) :=
                mul_le_mul_of_nonneg_left hle1 hCp.le
            _ ≤ (Cp + Cq) * Real.log ((N : ℝ) + 2) ^ (ep + eq) := by
                apply mul_le_mul_of_nonneg_right (by linarith) (le_trans hpos1 hle1)
  · intro y hy ω'
    have hPpos : 0 < (RecoveryStorage3SUM.FN.params N T D f).P := by
      have := (Nat.find_spec (Nat.exists_infinite_primes N)).2.pos
      simpa [RecoveryStorage3SUM.FN.params, RecoveryStorage3SUM.FN.primeAbove] using this
    obtain ⟨m, hm1, hm2⟩ := hq b (le_trans (le_max_left _ _) (le_max_right _ _)) N T f hN hT hTN hf
      (fun i => draw (ω i) (RecoveryStorage3SUM.FN.params N T D f).P)
      (fun i => RS3_FNRAM.draw_lt _ _ hPpos) mP h3 y hy ω'
    refine ⟨m, ?_, hm2⟩
    apply RS3_FNRAM.oexec_mono N f Q ω' _ 0 0 _ _ hm1
    apply Nat.ceil_le_ceil
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc Cq * Real.log ((N : ℝ) + 2) ^ eq ≤ Cq * Real.log ((N : ℝ) + 2) ^ (ep + eq) :=
          mul_le_mul_of_nonneg_left hle2 hCq.le
      _ ≤ (Cp + Cq) * Real.log ((N : ℝ) + 2) ^ (ep + eq) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (le_trans hpos2 hle2)
