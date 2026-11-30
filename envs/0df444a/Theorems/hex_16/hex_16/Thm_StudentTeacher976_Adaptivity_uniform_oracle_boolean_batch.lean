-- Prove2me | Theorems.hex_16.hex_16.Thm_StudentTeacher976_Adaptivity_uniform_oracle_boolean_batch
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_boolean_batch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:15:35.762164+00:00
-- url     : https://prove2.me/theorems/1616c99b-467e-5af4-9f95-39a345660b05
-- title:
--   Uniform oracle aggregation of a supplied batch of Boolean computations
-- statement:
--   Let $i\ge0$ and let $F$ be a uniform string function in $\mathrm{FP}^{\Sigma_i^p}$. For each supplied list of words $\ell$, write $b(w)$ for the first bit of $F(w)$, using false for the empty output. There are two fixed uniform functions $A,B\in\mathrm{FP}^{\Sigma_i^p}$ such that
--
--   $$A(\langle\ell\rangle)=[\mathop{\mathrm{OR}}_{w\in\ell}b(w)],\qquad B(\langle\ell\rangle)=[\mathop{\mathrm{AND}}_{w\in\ell}b(w)].$$
--
--   The empty disjunction is false and the empty conjunction is true. Running time is polynomial in the complete self-delimiting list encoding, including all supplied words. The same two programs handle every list length; their oracles and clocks are chosen before the list. The programs also halt on malformed encodings. This supplies the batch verification and acceptance aggregation used in the source's decision algorithm. It does not bound the number of different inputs or teacher replies across separate runs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized student combines verified coordinate witnesses and p21 Algorithm1 lines2–4 accepts when any supplied simulation yields a valid witness; Section1.2.1 pp6–7 deterministic oracle computation conventions. Operational finite-list Boolean aggregation used in those procedures.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_boolean_batch (i : ℕ) (F : Word → Word) (hF : InFP i F) :
    ∃ A B : Word → Word, InFP i A ∧ InFP i B ∧ ∀ l : List Word,
      A (tup l) = [l.any fun w => (F w).headD false] ∧
      B (tup l) = [l.all fun w => (F w).headD false] := by sorry
