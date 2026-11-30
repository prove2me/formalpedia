-- Prove2me | Theorems.hex_1d.hex_5e.Thm_StudentTeacher976_Adaptivity_uniform_early_stopping_oracle_iteration
-- name    : StudentTeacher976.Adaptivity.uniform_early_stopping_oracle_iteration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:11:30.456915+00:00
-- url     : https://prove2.me/theorems/1d5e7d20-5546-5d80-b8b6-016419093241
-- title:
--   Uniform bounded simulation stops at its first terminal condition
-- statement:
--   Fix a hierarchy level $i$, uniform oracle word functions $F,C\in\mathrm{FP}^{\Sigma_i^p}$, and a pure polynomial-time preparation returning a unary budget $T(x)$ and initial state $s_0(x)$. Assume a polynomial $B$ bounds every state of the original iteration through that budget. Define the stopped step by retaining the state when the first bit of $C$ is true, and otherwise applying $F$. Then its bounded iteration is uniform in the same oracle class:
--
--   $$G(x)=S^{T(x)}(s_0(x)),\qquad S(s)=\begin{cases}s&\operatorname{head}_{\mathrm{false}}(C(s))=\mathrm{true},\\F(s)&\text{otherwise}.\end{cases}$$
--
--   Moreover, for every input some $j\le T(x)$ satisfies
--
--   $$G(x)=F^j(s_0(x)),\qquad \forall k<j:\operatorname{head}_{\mathrm{false}}(C(F^k(s_0(x))))=\mathrm{false},$$
--
--   and either $j=T(x)$ or the stopping bit at the returned state is true. The zero-budget case is included. One actual fixed-oracle program and a global polynomial clock realize $G$. This models bounded simulation with a terminal flag without assuming the original step is absorbing.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21 fixed-teacher runs and Algorithm1 bounded simulation with terminal acceptance/rejection; Definition1.2 p7 round-bounded computation. Operational early-stopping loop with an inherited polynomial state-size bound.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.uniform_early_stopping_oracle_iteration (i : ℕ) (F C : Word → Word) (hF : InFP i F) (hC : InFP i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ)
    (horbit : ∀ x : Word,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    InFP i (fun x => S^[(prep x).1] (prep x).2) ∧
      ∀ x : Word, ∃ j≤(prep x).1,
        S^[(prep x).1] (prep x).2 = F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by sorry
