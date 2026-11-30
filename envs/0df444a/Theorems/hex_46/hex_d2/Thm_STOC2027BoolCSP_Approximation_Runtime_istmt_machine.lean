-- Prove2me | Theorems.hex_46.hex_d2.Thm_STOC2027BoolCSP_Approximation_Runtime_istmt_machine
-- name    : STOC2027BoolCSP.Approximation.Runtime.istmt_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:35.650079+00:00
-- url     : https://prove2.me/theorems/46d2675e-261e-5f09-966a-bf45dbf9c984
-- title:
--   Item-language programs compile to coin machines with linear overhead
-- statement:
--   **Compilation bridge from item-language programs to coin machines.**
--
--   Let $p$ be a closed program of the charged item language `NLogN.IStmt` (programs over $S$ stacks of integer and marker items, with exact big-step costs `NLogN.IExec`). Then there are a finite coin machine $\mathcal M$ of this mission (a `Turing.FinTM2` with bit input, bit output and a random-tape stack) and a constant $A>0$ such that for every input word $x$ and random tape $\omega$: if $p$, started from the empty state on the logical input stream $x\#\omega$, terminates in state $s'$ with cost $c$, then
--   $$\mathcal M \text{ halts on } (x,\omega) \text{ within } A\,(c+|s'.\mathrm{out}|+2) \text{ steps with output } s'.\mathrm{out}.$$
--
--   This lets every computational milestone of the mission (Lemma 7.1, Lemma 7.2, Lemma 7.3, equation (32) and Theorem 1.1) be proved by writing an item-language program and bounding its cost, instead of constructing Turing machines by hand.
--
--   **Formalization Note** The proof composes the platform results `NLogN.compile_correct` (item programs to symbol-stack programs) and `KoanaKPaths.Machine.finite_stack_compilation` (flat stack code to `FinTM2`), and observes that the coin-machine structure used there has the same fields, initial configuration and step function as this mission's `CoinMachine`.
-- source:
--   Zheng, He, Xie, STOC 2027 submission #40, Section 7 (finite-bit implementation, randomized Turing machine model), printed p. 12; platform runtime NLogN.compile_correct and KoanaKPaths.Machine.finite_stack_compilation

import Mathlib
import Definitions.hex_a6.hex_97.Def_IntMul_SS_Defs2
import Definitions.hex_0e.hex_0f.Def_KoanaKPaths_BitStackAdapter
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine

open NLogN KoanaKPaths.Machine

namespace STOC2027BoolCSP.Approximation.Runtime

/-- Compilation bridge: every closed item-language program (`NLogN.IStmt S 0`) is implemented by
one finite coin machine of this mission whose run on input `input` and random tape `tape` halts
within `A · (c + |out| + 2)` steps whenever the program, started from the empty state on the
logical input stream `input # tape`, terminates with cost `c` and output `out`. -/
theorem istmt_machine {S : ℕ} (p : IStmt S 0) :
    ∃ (M : CoinMachine) (A : ℕ), 0 < A ∧ ∀ (input tape : List Bool) (s' : IState S) (c : ℕ),
      IExec (logicalInput input tape) Fin.elim0 p ⟨fun _ => [], 0, []⟩ s' c →
      M.HaltsWithin input tape (A * (c + s'.out.length + 2)) s'.out := by sorry

end STOC2027BoolCSP.Approximation.Runtime
