-- Prove2me | Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function
-- name    : StudentTeacher976.Adaptivity.advice_decision_iff_advised_boolean_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:31:36.673297+00:00
-- url     : https://prove2.me/theorems/00fcc44e-ffdf-552c-b50f-471f8967f317
-- title:
--   Operational advice decisions are exactly advised first-bit functions
-- statement:
--   For every hierarchy level $i$ and binary-word language $L$, the operational polynomial-advice decision class has the equivalent first-bit formulation
--
--   $$L\in\Delta_{i+1}^p/\mathrm{poly}\quad\Longleftrightarrow\quad
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\ \forall x,\quad
--   x\in L\iff\operatorname{head}(F(x),\mathrm{false})=\mathrm{true}.$$
--
--   Both sides use actual finite transition-table oracle programs, one fixed hierarchy oracle, global polynomial clocks and one polynomially bounded advice word per original input length. Advice need not be computable. Empty output words have decision bit false. This gives a reusable interface between machine-level advice decisions and composed advised word functions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 deterministic oracle decision/function conventions, Theorem1.4 p7 polynomial advice, and Section3.1 pp20–21 Algorithm1. Supporting operational equivalence preserving the source fixed-machine and length-uniform advice quantifiers.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advice_decision_iff_advised_boolean_function (i : ℕ) (L : Language) :
    L∈DeltaPoly i ↔ ∃ f : Word → Word,InFPAdvice i f ∧ ∀ x,x∈L ↔ (f x).headD false=true := by sorry
