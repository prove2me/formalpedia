-- Prove2me | Theorems.hex_23.hex_29.Thm_MultidimBFM_theorem_4_7_v2
-- name    : MultidimBFM.theorem_4_7_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:41:56.105147+00:00
-- url     : https://prove2.me/theorems/23290f47-1bed-54bf-aaa9-06f5a6922cd1
-- title:
--   Theorem 4.7 — XOS-BFInExp (λ = 0.5) is BF in expectation with value ≥ OPT_Bench/64 and runs in polytime with a demand oracle (corrected: ∅ at V₁ = 0)
-- statement:
--   For a nonnegative XOS valuation, monotone normalized cost classes (no no-overbidding) and $B>0$, Algorithm XOS-BFInExp with $\lambda=0.5$ and any optimal solution of LP (1), along with suitable payments, is a budget-feasible-in-expectation mechanism with expected value at least $\mathrm{OPT}_{Bench}(v,B,c)/64$ on every $c\in C$.
--
--   **Polytime clause.** There are one oracle program $P$ and one polynomial $p$ such that for every instance as above (with rational $B$) and every local family of correct demand oracles (demand, value and cost ports, one oracle per reported profile), there are an optimal LP (1) rule and payments $p_i(\omega,c,T)$, depending on the random partition $\omega$ of the players and on the outcome $T$, for which the mechanism (draw $\omega$ uniformly, then $T\sim x^*$; pay $p_i(\omega,c,T)$) is budget feasible in expectation (truthful in expectation, expected total payment at most $B$, IR and NPT for every partition and every outcome of positive probability) with expected value at least $\mathrm{OPT}_{Bench}(v,B,c)/64$, and $P$ runs that mechanism: on every report $c\in C$ with rational data of bit length $\le\sigma$, every run halts within $p(\sigma+|\text{input}|)$ work and the output list ($\mathbf 1_T$ followed by the $k$ payments) has the law of $(T,p(\omega,c,T))$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: XOS valuation v : 2^U → ℝ₊ (maximum of finitely many additive functions, coefficients of any sign), normalized → CompDesignBFM.IsXOS v together with IsValuation v (v(∅) = 0, v ≥ 0); reason: same class: the published definition is the maximum of a nonempty finite family of real additive clauses and bundles nothing else
--   - encoding: budget B (the algorithm divides by B) → 0 < B; reason: nondegeneracy: κ = λV₁/B is undefined at B = 0, and a negative budget admits no outcome
--   - reading: argmax / argmin steps (ties unspecified) → every selection rule meeting the argmax / argmin specification, quantified universally; reason: a mechanism is a fixed function of the reports; the claim has to hold whichever optimizer the oracle returns
--   - encoding: randomized mechanism with payments for each random outcome → lottery: outcome distribution bfInExpProb and an existential payment vector per (report profile, outcome); reason: without loss of generality: the conditional expectation of the payments given the outcome preserves expected utilities and payments and IR / NPT pointwise
--   - correction: LP (1) with κ = λV₁/B for every V₁ = LP*₁ ≥ 0 → outcome ∅ when V₁ = 0; reason: at V₁ = 0 the price κ is 0 and the payments (1/κ)(…) of Lemma 4.9 are undefined; an optimal x* may then put mass on a costly zero-value set, for which no IR payment fits the budget; the value bound is unaffected since it needs V₁ > 0 (DISPROOF.md)
--   - encoding: runs in polytime (no machine model named) → one fixed program of the published oracle RAM SantaClausNSW.MaxMin.Program (exact rationals, bit-cost work, fair coins and exact sampling from an explicit rational distribution) and one fixed polynomial p, chosen before the instance; every run halts within p(σ + |input|) work (HaltsWithin), σ bounding the bit length of every v(S) and c_i(S); reason: the standard bit-cost RAM with an oracle, already used for Theorems 2.1 and 8.1; the mechanism draws its random choices with the machine’s coin and sample instructions
--   - encoding: real data v, c, B → in the polytime clause B ∈ ℚ, and the realization is required on every report c ∈ C all of whose values v(S), c_i(S) are rationals of bit length ≤ σ (for every such σ); the mechanism clauses stay over ℝ; reason: an algorithm’s input is finite; irrational reports cannot be input
--   - encoding: given a demand oracle (in addition to a value oracle, p. 11) → IsDemandOracleFamily: ports 0 (demand with price function κ·c over subsets of A), 1 (value v(S)) and 2 (cost c_i(S)); reason: the cost functions are the reports, part of the input; values come from the value oracle the paper assumes alongside
--   - reading: a (constrained) demand oracle for the class C takes q ∈ C, κ ≥ 0 (and Val), A ⊆ U and returns an argmax over subsets of A (p. 11, PDF 12) → a family orc of oracles, one per reported profile, correct on every rational report in C, whose answer to a (constrained-)demand question over A depends only on the price function c(S), S ⊆ A (IsLocalOracleFamily); reason: p. 11 defines the oracle as a function of its input; without locality an oracle reached through one report could depend on other players’ reports, and the program would not run a fixed mechanism
--   - reading: the mechanism runs in polytime (its argmax steps return whatever the oracle / subroutine returns) → the program realizes the mechanism for some selection rules (and payments) meeting the theorem’s specifications: on every rational report the law of the output list (1_S followed by the k payments) equals the mechanism’s outcome law (Realizes / RealizesMix / RealizesLottery); reason: an implementation fixes the ties through its oracle answers; the mechanism clauses already hold for every rule, so the realized rule inherits them
--   - correction: in the polytime clause, one payment vector per outcome $T$ (the lottery encoding, payments averaged over the partitions that lead to $T$) → payments per (partition, outcome), the output list having the law of $(T,p(\omega,c,T))$ (`SplitLotteryMech`, `RealizesSplitLottery`); reason: Lemma 4.9 fixes the random partition and pays $(\mu_i/E\,\mathrm{cost}_i)\,c_i(T\cap G_i)$, with $\mu_i$ and $E\,\mathrm{cost}_i$ computed from that partition's LP solution; the average of these payments over all $2^k$ partitions with the same outcome is a different quantity, which the algorithm does not output and which cannot be computed with polynomially many oracle queries; the mechanism clause (first paragraph) is unchanged, since for existence averaging the payments loses nothing; excluded cases: none
--
--   **Formalization Note.** This statement supersedes `MultidimBFM.theorem_4_7`, whose polytime clause was disproved as formalized: it required the program to output, for each outcome, the payment averaged over all random partitions leading to that outcome, and that average cannot be computed with polynomially many demand queries. The split-lottery definitions are in `Def_MultidimBFM_Section4_v2`; all other definitions are unchanged.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 4.7, p. 18, PDF 19

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_79.hex_e1.Def_MultidimBFM_Section4_v2

namespace MultidimBFM

open SantaClausNSW.MaxMin

/-- **Theorem 4.7** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Theorem 4.7, p. 18, PDF 19). Taking `λ = 0.5` in Algorithm
XOS-BFInExp, along with suitable payments, we obtain a budget-feasible-in-expectation mechanism
that obtains expected value at least `OPT_Bench(v, B, c)/64`. The mechanism runs in polytime given
a demand oracle.

First conjunct (mechanism clauses): for every instance and every optimal LP (1) rule there are
payments making the lottery budget feasible in expectation with the value bound.
Second conjunct (polytime clause): one oracle program `P` and one polynomial `p` such that on every
instance, with any local family of correct demand oracles, `P` runs XOS-BFInExp (for an optimal LP
(1) rule and payments for which the mechanism clauses hold): on every rational report `c ∈ C` every
run halts within `p(σ + |input|)` work and the output (`1_T`, payments) has the mechanism's law.

**Formalization Note.** XOS valuation `v ≥ 0`, monotone normalized cost classes (no
no-overbidding), `B > 0` (rational in the polytime clause, as it is part of the input); when
`V₁ = LP*₁ = 0` the outcome is `∅` (boundary repair: `κ = 0`). The mechanism is a lottery (outcome
distribution `bfInExpProb`, payments per outcome); this is without loss of generality for budget
feasibility in expectation (see `Def_MultidimBFM_Mechanism`). The machine, the oracle ports and
the realization are those of `Def_MultidimBFM_Oracles` and `Def_MultidimBFM_OracleMechs`.

**Formalization Note (v2).** In the polytime clause the mechanism is a split lottery
(`SplitLotteryMech`, `Def_MultidimBFM_Section4_v2`): the payments are a function of the random
partition and of the outcome, as in Lemma 4.9, and the program's output list has the law of `(T,
pay ω c T)` for a uniformly random split `ω` and `T ~ x*`. The first conjunct is unchanged.
Supersedes `theorem_4_7`, whose polytime clause asked the program to output the payment averaged
over all partitions leading to the same outcome. -/
theorem theorem_4_7_v2 :
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B →
      ∀ (xsel : Split k → Profile n k → Finset (Fin n) → ℝ), IsBFInExpSel owner C v B (1 / 2) xsel →
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (bfInExpProb owner v B xsel) pay).IsBFInExpectation owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 64 ≤
            (LotteryMech.mk (bfInExpProb owner v B xsel) pay).expValue v c) ∧
    (∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsDemandOracleFamily owner C v orc →
      ∃ xsel : Split k → Profile n k → Finset (Fin n) → ℝ,
        IsBFInExpSel owner C v (B : ℝ) (1 / 2) xsel ∧
      ∃ pay : Split k → Profile n k → Finset (Fin n) → Fin k → ℝ,
        (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).IsBFInExpectation
          owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner v (B : ℝ) c / 64 ≤
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesSplitLottery P (orc c) (mechInput owner σ B)
            (p.eval (instSize σ (mechInput owner σ B)))
            (SplitLotteryMech.mk (bfInExpCondProb owner v (B : ℝ) xsel) pay) c) := by sorry

end MultidimBFM
