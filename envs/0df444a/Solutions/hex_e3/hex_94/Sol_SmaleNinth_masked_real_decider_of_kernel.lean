-- Prove2me | solution 1 for SmaleNinth.masked_real_decider_of_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:17:28.266147+00:00
-- url     : https://prove2.me/submissions/9ba74a0a-f5ea-4246-8187-4d8a7b9a5184

import Definitions.hex_e5.hex_d5.Def_OAILP_Recovery_ConstraintBases
import Definitions.hex_ad.hex_88.Def_OAILP_Recovery_MaskedPreparationCost
import Definitions.hex_51.hex_b0.Def_OAILP_RAM_CallablePublicDecision
import Definitions.hex_d4.hex_b1.Def_OAILP_RAM_CallableReentrant
import Definitions.hex_6e.hex_3e.Def_OAILP_RAM_CallableOddCalls
import Definitions.hex_ce.hex_4d.Def_OAILP_RAM_CallableOddLeaf
import Definitions.hex_d2.hex_09.Def_OAILP_RAM_RAMPolynomial
import Theorems.hex_91.hex_c6.Thm_SmaleNinth_matrix_native_call_ports
import Theorems.hex_ce.hex_44.Thm_SmaleNinth_masked_input_ordered_field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Lean.Elab.Tactic.Omega

open Matrix Polynomial OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Geometry OAI.Optimization.LinearProgramming.Recovery
open scoped Matrix

private theorem preparationBound (h n : ℕ) :
    MaskedInput.programTime h n ≤ MaskedDecision.preparePolynomial.eval (h+n) := by
  simp only [MaskedDecision.preparePolynomial, eval_add, eval_mul, eval_X, eval_pow, eval_one, eval_ofNat]
  unfold MaskedInput.programTime MaskedInput.time MaskedInput.words uniformTableTime uniformEntryTime
  have prod : h*n ≤ (h+n)^2 := by rw [pow_two]; gcongr <;> omega
  gcongr <;> omega

theorem solution (p : RAM.Program) (c e : ℕ)
    (checks : ∀ (h n : ℕ) (hn : 0 < n) (M : Matrix (Fin h) (Fin n) ℝ),
      ∃ k, ∃ t : Fin (k+1) → RAM.State ℝ, k ≤ RAM.polyBound c e (h+n) ∧
        RAM.Trace p (RAM.start [h,n] (encodedGramInput M)) k t ∧
        ∃ bit : Bool, (t (Fin.last k)).output = some bit.toNat ∧
          (bit = true ↔ ∃ z : Fin n → ℝ, M *ᵥ z = 0 ∧ 0 ≤ z ∧ 0 < z ⟨0,hn⟩)) :
    ∃ (q : RAM.Program) (C E : ℕ), ∀ (h n : ℕ) (hn : 0 < n)
      (M : Matrix (Fin h) (Fin n) ℝ) (S : Finset (Fin n)),
      ∃ k, ∃ t : Fin (k+1) → RAM.State ℝ, k ≤ RAM.polyBound C E (h+n) ∧
        RAM.Trace q (RAM.start [h,n] (MaskedInput.bundle M S)) k t ∧
        ∃ bit : Bool, (t (Fin.last k)).output = some bit.toNat ∧
          (bit = true ↔ ∃ z : Fin n → ℝ, (maskedEquations M S) *ᵥ z = 0 ∧ 0 ≤ z ∧ 0 < z ⟨0,hn⟩) := by
  obtain ⟨ports, portsClock, fixed, load⟩ := SmaleNinth.matrix_native_call_ports (K := ℝ)
  letI : ports.FixedAccess := fixed
  let first := Odd.leaf MaskedInput.program
  let call := Fragment.stage (.invoke p 2 (Odd.sink (.index 154)))
  let worker := first.seq (ports.seq call)
  haveI : worker.FixedAccess := by unfold worker first call Fragment.stage Odd.leaf; infer_instance
  let guard := Odd.cond (.addrLT 153 154)
  let lengthTerm : Tape.AddressTerm 2 := .reg 0 * .reg 1 + .reg 1
  let capClock : Polynomial ℕ := X^2+2
  let queryClock : Polynomial ℕ := Polynomial.C c*(2*X+1)^e
  let clock : Polynomial ℕ := 4*MaskedDecision.preparePolynomial + portsClock.comp (2*X) +
    (19*capClock+225+(2*queryClock+2))
  let workC := clock.eval 1
  let workE := clock.natDegree
  let publicClock := Boot.publicDecisionTime lengthTerm worker guard workC workE
  refine ⟨Boot.publicDecision lengthTerm worker guard 1 0 workC workE, publicClock.eval 1,
    publicClock.natDegree, ?_⟩
  intro h n hn M S
  let P := fun _ : ℝ => True
  let blank := (start [] ([] : List ℝ)).memory
  let D := maskedEquations M S
  let xs := encodedGramInput D
  let cap := (h+n)*n+2
  obtain ⟨caller, prepSteps, prepBound, prepared, header, data⟩ :=
    SmaleNinth.masked_input_ordered_field M S P True.intro True.intro (fun _ => True.intro)
  obtain ⟨mid, stagedPorts, raw, zero⟩ := load (h+n) n (MaskedInput.base h n) D blank caller
    header.height header.width header.source data
  obtain ⟨k, tr, bound, trace, bit, halt, answer⟩ := checks (h+n) n hn D
  let fromCheck := (tr (Fin.last k)).memory
  let out := Odd.memory fromCheck (mid.putIndex 154 bit.toNat)
  have small : bit.toNat < 2 := by cases bit <;> decide
  have invoked := Odd.invoke_packed 2 (.index 154) P mid [h+n,n] xs tr
    small (fun _ => True.intro) trace (fun _ _ => True.intro) halt (fun _ => True.intro)
  have old : Footprint 0 (blank.atPC 0) := ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have dataRoom : xs.length ≤ cap := by
    simp only [xs, cap, encodedGramInput, List.length_ofFn]
    omega
  have indexRoom : [h+n,n].length ≤ cap := by change 2 ≤ (h+n)*n+2; omega
  have performed := Fragment.stage_of_run (blank.atPC 0) mid (MaskedInput.base h n) 512 0 cap xs [h+n,n]
    raw (fun _ => True.intro) (fun _ => True.intro) True.intro old (by dsimp [cap]; omega) dataRoom indexRoom invoked
  have setup := Odd.leaf_run P blank (fun _ => True.intro) prepared
  have started := setup.seq (stagedPorts.seq performed)
  have prefixTime : prepSteps ≤ MaskedDecision.preparePolynomial.eval (h+n) :=
    prepBound.trans (preparationBound h n)
  have capBound : cap ≤ capClock.eval (h+n) := by
    simp only [cap, capClock, eval_add, eval_pow, eval_X, eval_ofNat]
    rw [pow_two]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 2
  have queryBound : k ≤ queryClock.eval (h+n) := by
    simp only [queryClock, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
    apply bound.trans
    unfold polyBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have portsBound : portsClock.eval (h+n+n) ≤ portsClock.eval (2*(h+n)) := by
    rw [eval_eq_sum,eval_eq_sum]
    unfold Polynomial.sum
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have elapsed : 4*prepSteps + (portsClock.eval (h+n+n) + (19*cap+225+(2*k+2))) ≤ clock.eval (h+n) := by
    simp only [clock, eval_add, eval_mul, eval_comp, eval_X, eval_ofNat]
    omega
  have ideal : worker.Run P (Odd.memory blank (start [h,n] (MaskedInput.bundle M S)).memory)
      (polyBound workC workE (h+n)) out := started.mono (elapsed.trans (polynomial_eval_le_polyBound clock (h+n)))
  have length : (MaskedInput.bundle M S).length = lengthTerm.value (Boot.dimensions h n) := by
    change (MaskedInput.bundle M S).length = h*n+n
    simp [MaskedInput.bundle, encodedGramInput]
  have guardBit : guard.test out = bit := by
    change (Odd.cond (.addrLT 153 154)).test (Odd.memory fromCheck (mid.putIndex 154 bit.toNat)) = bit
    rw [Odd.cond_test]
    cases bit <;> simp [Cond.test, Memory.putIndex, zero]
  obtain ⟨steps, time, full, traceAll, mark, _, _⟩ := Boot.publicDecision_correct lengthTerm worker guard 1 0
    workC workE h n (MaskedInput.bundle M S) P out length (fun _ => True.intro) True.intro ideal
  rw [guardBit] at mark
  exact ⟨steps, full, time.trans (polynomial_eval_le_polyBound publicClock (h+n)), traceAll, bit,
    by cases bit <;> exact mark, answer⟩



