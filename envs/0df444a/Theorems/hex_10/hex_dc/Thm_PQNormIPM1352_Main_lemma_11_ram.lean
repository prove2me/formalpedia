-- Prove2me | Theorems.hex_10.hex_dc.Thm_PQNormIPM1352_Main_lemma_11_ram
-- name    : PQNormIPM1352.Main.lemma_11_ram
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T16:50:11.714397+00:00
-- url     : https://prove2.me/theorems/10dc83df-f898-5c99-a656-c31f9040e3c2
-- title:
--   Lemma 11 on an explicit-memory real RAM — NewtonSolve in time $\tilde O(s\log(1/\delta))$
-- statement:
--   Let $p\ge q>1$, let a preprocessed sparsity pattern with $s$ entries and values $a$ be given, let $K$ and the barrier $F$ be those of the mission, $x\in\mathrm{int}(K)$, $H=\nabla^2F(x)$, $0<\delta<1$, $\eta>0$, and let $\Delta=-H^{-1}\nabla\Phi_\eta(x)$ be the Newton step of $\Phi_\eta=F+\eta\langle-\bar a,\cdot\rangle$.
--
--   **Statement.** There is one program for the real RAM with explicit memory and one input address such that for all solver-contract constants $c_0,k_0$ there are $C,k$ with: for every solver oracle meeting the contract of Theorem 2, on the input $(\text{pattern},a,x,p,q,\delta,\eta)$ given in memory, every halted run has an output vector $\tilde\Delta$ with
--
--   $$
--   \|\tilde\Delta-\Delta\|_H\le\delta\,\|\Delta\|_H ,
--   $$
--
--   and the expected running time is at most $C\,(s+1)\,\log(m+n+s+2)^k\,(1+\log(1/\delta))$; in particular the run halts with probability one.
--
--   This is Lemma 11 (the guarantee of Algorithm 4, NewtonSolve) on the machine used by the mission's goal, in which the interpreter charges every instruction, memory accesses included. The milestone Lemma 11 states it for a fixed program of an earlier term language, where index work is charged by `tick` nodes in the program text; an audit by Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung and Yi Lee showed that the interpreter of that language cannot check that every access is charged.
--
--   Differences from the source:
--   - encoding: "Algorithm 4 … in time …" → a program of the real RAM of the definition `PQNormIPM1352_Main_RealRAM` with the layout of `PQNormIPM1352_Main_RealRAMLayout`; the accuracy clause is for every halted configuration reachable with positive probability, and the time clause bounds the expected accumulated cost.
--   - generalization: the statement asks for some program with the guarantee, not for Algorithm 4 itself; reason: the mission's goal is stated in the same way, and the concrete Algorithm 4 is fixed by the milestone Lemma 11.
--   - encoding: the program and the address are fixed before the solver constants; $C$ and $k$ depend only on $c_0,k_0$.
-- source:
--   Marco Pirazzini, Daniel Spielman, A Fast and Accurate Algorithm for the p → q Norm of Sparse Non-Negative Matrices, STOC 2027 submission #1352 (October 2026), Lemma 11, p. 17 (Algorithm 4)

import Mathlib
import Definitions.hex_f8.hex_ce.Def_PQNormIPM1352_Main_Barrier
import Definitions.hex_45.hex_5a.Def_PQNormIPM1352_Main_IPM
import Definitions.hex_62.hex_df.Def_PQNormIPM1352_Main_Prog
import Definitions.hex_2a.hex_de.Def_PQNormIPM1352_Main_RealRAM
import Definitions.hex_11.hex_5e.Def_PQNormIPM1352_Main_RealRAMLayout
open scoped ENNReal

namespace PQNormIPM1352.Main

/-- **Lemma 11 on the real RAM with explicit memory** (Pirazzini–Spielman, STOC 2027 #1352,
p. 17). There are a program `Q` of the real RAM and an input address `base ≥ 4` such that for
every pair of solver-contract constants `c₀, k₀` there are constants `C, k` with: for every solver
oracle meeting the contract of Theorem 2 with `c₀, k₀`, every preprocessed pattern with `s`
entries and values `a`, every `p ≥ q > 1`, every `x ∈ int(K)`, `0 < δ < 1` and `η > 0`, started
from the layout `subConfig`,
* in every halted configuration reachable with positive probability the output vector `Δ̃`
  satisfies `‖Δ̃ − Δ‖_H ≤ δ ‖Δ‖_H`, where `Δ` is the Newton step of `Φ_η` at `x` and `H = ∇²F(x)`;
* the expected running time is at most `C (s + 1) log(m + n + s + 2)^k (1 + log(1/δ))` (in
  particular the run halts with probability one). -/
theorem lemma_11_ram : ∃ (Q : RamProgram) (base : ℕ), 4 ≤ base ∧
    ∀ c₀ k₀ : ℕ, ∃ (C : ℝ) (k : ℕ), ∀ S : Solver, SatisfiesContract S c₀ k₀ →
    ∀ {m n s : ℕ} (P : SparsePattern m n s), P.Preprocessed →
    ∀ (a : Fin s → ℝ) (p q : ℝ), 1 < q → q ≤ p →
    ∀ x ∈ interior (P.setK p q), ∀ δ η : ℝ, 0 < δ → δ < 1 → 0 < η →
      (∀ (t : ℕ), ∀ c ∈ (runSteps S Q (subConfig base P a x p q δ η) t).support, IsHalted Q c →
        localNorm (P.barrierF p q) x
            (outVec c (m + n + s) - newtonStep (penalized (P.barrierF p q) (P.cvec a) η) x) ≤
          δ * localNorm (P.barrierF p q) x
            (newtonStep (penalized (P.barrierF p q) (P.cvec a) η) x)) ∧
      expectedTime S Q (subConfig base P a x p q δ η) ≤
        ENNReal.ofReal (C * (s + 1) * Real.log (m + n + s + 2) ^ k * (1 + Real.log (1 / δ))) := by sorry

end PQNormIPM1352.Main
