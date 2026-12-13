-- Prove2me | Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
-- name    : Arm64Ct.ctCallOut_of_treach
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.589405+00:00
-- url     : https://prove2.me/theorems/2048061c-6089-56bc-80e8-33d17e4f31b7
-- title:
--   A callee constant-time contract from lockstep execution
-- statement:
--   For every kernel `k`, `CtCallOut Loaded Env Kept retSites Outer (kernelProgram k) entry Pre secIn secOut Post` holds when, for every ghost input `p` and every pair `s` of states at `entry` that are running, loaded, not at the call's own stop, entered as the contract requires (`Env`, `PSTATE.DIT` set, stack pointer 16-byte aligned, return address in `retSites`, `Pre p`), and low-equivalent for `secIn p`, lockstep execution to the nested stop (`NStop Outer (s b)`) reaches a pair of states that are each the call's return (`CallStop`), loaded, low-equivalent for `secOut p w (s false) (S' false)`, and each satisfy `Kept`, unchanged `PSTATE.DIT` and `Post p w`, for one common ghost output `w`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a rule turning lockstep execution into a contract; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.ctCallOut_of_treach (k : State → State) {Loaded Env : State → Prop}
    {Kept : State → State → Prop} {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p (s : Bool → State), (∀ b, (s b).pc = entry) → (∀ b, (s b).status = .Running) →
      (∀ b, Loaded (s b)) → (∀ b, ¬ CallStop (s b) (s b)) →
      (∀ b, Env (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ retSites ∧ Pre p (s b)) →
      LowEq (secIn p) (s false) (s true) →
      TReach (kernelProgram k) (fun b => NStop Outer (s b)) s (fun S' =>
        (∀ b, CallStop (s b) (S' b)) ∧ Loaded (S' false) ∧ Loaded (S' true) ∧
        ∃ w, LowEq (secOut p w (s false) (S' false)) (S' false) (S' true) ∧
          ∀ b, Kept (s b) (S' b) ∧ (S' b).dit = (s b).dit ∧ Post p w (s b) (S' b))) :
    CtCallOut Loaded Env Kept retSites Outer (kernelProgram k) entry Pre secIn secOut Post := by
  sorry
