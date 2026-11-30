-- Prove2me | Theorems.hex_44.hex_26.Thm_StudentTeacher976_Adaptivity_clocked_output_result_normalization
-- name    : StudentTeacher976.Adaptivity.clocked_output_result_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:38:15.12926+00:00
-- url     : https://prove2.me/theorems/4426acde-f869-5a76-b8fb-62c66b4eb4be
-- title:
--   Normalize a clocked oracle output to a halting result-aligned transducer
-- statement:
--   Fix any Boolean oracle $O$, a finite oracle transducer $M$, a polynomial deadline $p$, and a word function $F$ equal to its deadline output on every input:
--
--   $$\operatorname{output}(M^O,x,p(|x|))=F(x).$$
--
--   There are a finite machine $N$ using the same oracle and one polynomial clock $q$ such that for every input
--
--   $$\operatorname{result}(N^O,x,q(|x|))=\operatorname{some}(\operatorname{head}(F(x),\mathrm{false})),\qquad
--   \operatorname{output}(N^O,x,q(|x|))=F(x).$$
--
--   The new machine halts globally and aligns its result bit with its output word. The original machine is not required to halt by its deadline, and no complexity restriction is imposed on the supplied oracle. This is a program-normalization interface for the uniform oracle function and decision conventions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 oracle function/decision conventions and Definition1.2 p7 uniform students, Section3.1 pp20–21 fixed program simulation. Operational transducer normalization through the mission native finite-configuration protocol and oracle-protocol machine compiler; clocked substitution context: Gottesman, CMSC858L Spring2023 Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, Section9.4 p4.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.clocked_output_result_normalization (O : Oracle) (M : OTM) (p : Polynomial ℕ) (F : Word → Word)
    (hout : ∀ x,M.output O x (p.eval x.length)=F x) :
    ∃ (N : OTM) (q : Polynomial ℕ),∀ x,
      N.result O x (q.eval x.length)=some ((F x).headD false) ∧
      N.output O x (q.eval x.length)=F x := by sorry
