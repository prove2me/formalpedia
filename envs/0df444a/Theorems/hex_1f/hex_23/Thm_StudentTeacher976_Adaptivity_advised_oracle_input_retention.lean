-- Prove2me | Theorems.hex_1f.hex_23.Thm_StudentTeacher976_Adaptivity_advised_oracle_input_retention
-- name    : StudentTeacher976.Adaptivity.advised_oracle_input_retention
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:27:20.559871+00:00
-- url     : https://prove2.me/theorems/1f23380c-2302-5c53-b322-17c9b1d329c6
-- title:
--   Advised oracle computation retains its input using the same advice
-- statement:
--   For a hierarchy level $i$ and every advised oracle function $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$, retaining the original input preserves the class:
--
--   $$x\longmapsto\langle x,F(x)\rangle\ \in\ \mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.$$
--
--   The construction uses exactly the original advice family and polynomial advice-length bound. Its uniform realizer has one fixed hierarchy oracle and a global polynomial clock on every raw encoded input. This is the context preservation required when the advised student simulation retains its input and state while computing the next output.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 student input/history interface and Section3.1 pp20–21 advice-based student simulation and Algorithm1. Operational retention of the computational context with original-length advice.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_oracle_input_retention (i : ℕ) (F : Word → Word) (hF : InFPAdvice i F) :
    InFPAdvice i (fun x => tup [x,F x]) := by sorry
