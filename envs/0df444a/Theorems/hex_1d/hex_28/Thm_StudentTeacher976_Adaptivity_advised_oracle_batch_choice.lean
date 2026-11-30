-- Prove2me | Theorems.hex_1d.hex_28.Thm_StudentTeacher976_Adaptivity_advised_oracle_batch_choice
-- name    : StudentTeacher976.Adaptivity.advised_oracle_batch_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:45:29.791138+00:00
-- url     : https://prove2.me/theorems/1d289a40-2b2e-5d33-996a-544a0284d192
-- title:
--   Advised selection of the first passing supplied candidate
-- statement:
--   For every level $i$ and advised word function $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$, there is an advised same-level function $G$ satisfying
--
--   $$G(\langle d,\langle\ell\rangle\rangle)=\operatorname{head}_d\bigl(\operatorname{filter}_{w\mapsto\operatorname{head}_{\mathrm{false}}(F(w))}(\ell)\bigr)$$
--
--   for every supplied finite word list $\ell$ and fallback $d$. It returns the first passing supplied candidate, or the fallback when none passes. Order, repetitions, empty candidates and an empty fallback are permitted. One fixed oracle program with a global polynomial clock realizes $G$ using advice depending only on the original complete encoded input length. Entries may have different lengths, and the advice need not be computable. This supplies finite candidate selection for the source's advised simulation and witness normalization.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized student verifies supplied candidate witnesses, p21 Algorithm1 checks supplied witnesses and simulations; Theorem1.4 p7 polynomial-advice class. Operational finite first-valid selection in the advised implementation.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_oracle_batch_choice (i : ℕ) (F : Word → Word) (hF : InFPAdvice i F) :
    ∃ G : Word → Word, InFPAdvice i G ∧ ∀ (l : List Word) (d : Word),
      G (tup [d,tup l]) = (l.filter fun w => (F w).headD false).headD d := by sorry
