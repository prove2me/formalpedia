-- Prove2me | Theorems.hex_2a.hex_7d.Thm_StudentTeacher976_Adaptivity_advised_oracle_batch_map
-- name    : StudentTeacher976.Adaptivity.advised_oracle_batch_map
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:36:53.415624+00:00
-- url     : https://prove2.me/theorems/2a7db0e6-a4ff-5f7a-9785-c1156910fef6
-- title:
--   Oracle batch mapping with one advice word per batch length
-- statement:
--   For every hierarchy level $i\ge0$ and word function $f\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$, there is one function $G$ in the same advised oracle class such that
--
--   $$
--   G(\langle x_1,\ldots,x_k\rangle)
--   =\langle f(x_1),\ldots,f(x_k)\rangle
--   \qquad(k\ge0).
--   $$
--
--   The final program and its global polynomial clock are fixed before every encoded batch. Its single advice word depends only on the length of that whole encoded batch, even when entries have different lengths. The advice has one polynomial bound, may be noncomputable, and is shared by all batches of the same length. Empty batches are included and entry order is preserved.
--
--   This closure supports the advice-bearing reply-batch transformations in the mission. A polynomial advice table covers all component lengths that may occur inside one encoded batch, and bounded advised iteration computes the complete componentwise map.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 batches; Theorem1.4 p.7 length-uniform advice assumption; §3.1 pp.20–21 polynomial advice and Algorithm1. This is the operational advised encoded-batch closure used by causal presentation transfer. Polynomial clock substitution follows the fixed oracle-machine model, Gottesman, CMSC858L Spring2023 Lecture9, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 p.4.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_oracle_batch_map
    (i : ℕ) (f : Word → Word) (hf : InFPAdvice i f) :
    ∃ G : Word → Word,InFPAdvice i G ∧ ∀ l : List Word,G (tup l)=tup (l.map f) := by sorry
