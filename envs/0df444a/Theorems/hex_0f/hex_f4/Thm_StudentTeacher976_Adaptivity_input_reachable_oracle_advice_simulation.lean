-- Prove2me | Theorems.hex_0f.hex_f4.Thm_StudentTeacher976_Adaptivity_input_reachable_oracle_advice_simulation
-- name    : StudentTeacher976.Adaptivity.input_reachable_oracle_advice_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:22:41.400133+00:00
-- url     : https://prove2.me/theorems/0ff4ef13-805d-56d9-b8ab-b7c513e3b40f
-- title:
--   Actual-query advice simulation with access to the original input
-- statement:
--   Let $i\ge0$, let $M$ be a fixed finite-transition-table oracle machine with oracle $O$, let $p$ be a polynomial clock, and let $A$ be any set of original inputs. Suppose $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ is a total reply program that receives both the original input and a query. Assume it returns the correct bit at every actual query state of the original run on inputs in $A$:
--
--   $$
--   x\in A,\quad t<p(|x|),\quad c_t=M^O(x,t),\quad c_t\text{ is a query state}
--   \quad\Longrightarrow\quad
--   \operatorname{firstbit}(F(\langle x,\operatorname{query}(c_t)\rangle))=O(\operatorname{query}(c_t)).
--   $$
--
--   There are total programs $D,G\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ such that, for every $x\in A$,
--
--   $$
--   \begin{aligned}
--   D(x)&=[\operatorname{accept}_p(M^O,x)],\\
--   G(x)&=\operatorname{output}(M^O,x,p(|x|)).
--   \end{aligned}
--   $$
--
--   The clocked acceptance bit is true exactly when the machine has accepted at the specified clock; rejection and absence of a halted result give false. The output word is read from the actual work tape at that clock.
--
--   No decidability assumption is made on $A$. The advised programs are globally defined; their agreement with the original oracle computation is required on $A$. Their advice is polynomially bounded in the original input length, using fixed programs and bounds chosen before all inputs.
--
--   The reply implementation may inspect the original input throughout the computation. The simulation retains that input in its internal state without replacing the machine's input or changing the clock argument. This is the context-sensitive form of actual-query simulation used when an advice procedure answers queries relative to the current source input. It does not construct that reply implementation from a winning student or from decision hardness.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), Section3.1 Algorithm1 and its known-witness advice simulation, pp.20–21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Derived finite-machine simulation interface that retains the original input for its query-answering procedure; not a separately numbered assertion in the source. Exact internal state lengths use the mission’s existing tuple encoding. The conditional actual-query correctness hypothesis remains explicit.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.input_reachable_oracle_advice_simulation (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (hqueries : ∀ (x : Word),x∈A → ∀ (t : ℕ),t < p.eval x.length →
      let c := M.runCfg O x t
      c.state=3 → (F (tup [x,OTM.readBits c.query c.qhi])).headD false=O (OTM.readBits c.query c.qhi)) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by sorry
