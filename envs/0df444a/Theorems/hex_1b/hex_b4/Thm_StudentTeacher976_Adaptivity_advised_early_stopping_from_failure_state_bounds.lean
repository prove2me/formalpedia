-- Prove2me | Theorems.hex_1b.hex_b4.Thm_StudentTeacher976_Adaptivity_advised_early_stopping_from_failure_state_bounds
-- name    : StudentTeacher976.Adaptivity.advised_early_stopping_from_failure_state_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:05:55.335445+00:00
-- url     : https://prove2.me/theorems/1bb42829-9d33-5676-ae98-6d91d72e1edd
-- title:
--   Failed-state bounds suffice for advised stopped simulation
-- statement:
--   Fix a hierarchy level $i$, same-level oracle functions with polynomial advice $F$ and $C$, a polynomial-time initializer giving a step budget $N(x)$ and initial state $a(x)$, and any semantic input domain $D$. Suppose one polynomial $B$ bounds only the original-orbit states where the stopping test is still false and all preceding tests were false:
--
--   $$x\in D,\quad j\le N(x),\quad\forall k\le j\; C(F^k(a(x)))_0=0\quad\Longrightarrow\quad |F^j(a(x))|\le B(|x|).$$
--
--   The subscript denotes the first output bit, with an empty output interpreted as false. Define the stopped transition to retain a state when $C$ succeeds and otherwise apply $F$.
--
--   One globally clocked function $G\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ computes the complete stopped iteration on $D$. For each $x\in D$, some $j\le N(x)$ satisfies
--
--   $$G(x)=F^j(a(x)),\qquad j=N(x)\ \lor\ C(F^j(a(x)))_0=1,$$
--
--   and all tests strictly before $j$ are false. The supplied orbit bound need not hold at the first successful state. The initializer's polynomial output bound handles success at index zero; the transition function's polynomial output bound handles a first success reached from a preceding failed state. No bound is required on later original-orbit states.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21 terminal handling and Algorithm1 stopping at success; Definition1.2 p7 uniform causal computation. Derived clocking lemma for advised oracle realizers: only failed states need the supplied orbit bound, while the initializer and one-step program output bounds control the first successful state.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_early_stopping_from_failure_state_bounds (i : ℕ) (F C : Word → Word)
    (hF : InFPAdvice i F) (hC : InFPAdvice i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,
      (∀ k≤j,(C (F^[k] (prep x).2)).headD false=false) →
      (F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    ∃ G : Word → Word, InFPAdvice i G ∧ ∀ x∈D,
      G x=S^[(prep x).1] (prep x).2 ∧ ∃ j≤(prep x).1,
        G x=F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by sorry
