-- Prove2me | Theorems.hex_06.hex_9f.Thm_StudentTeacher976_Adaptivity_auxiliary_one_round_iff_uniform_positive_witnesses
-- name    : StudentTeacher976.Adaptivity.auxiliary_one_round_iff_uniform_positive_witnesses
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T10:07:51.031372+00:00
-- url     : https://prove2.me/theorems/069f991c-56d0-5940-9654-6474996267d2
-- title:
--   One-round witness tuples are exactly uniform positive-witness search
-- statement:
--   Let $W$ be an original-level polynomially bounded witness presentation of a language $L$, and let $r$ satisfy the source's admissible round-function assumptions. Write $R_{W,r}$ for the published raw witness-tuple relation, including its easy branch on malformed block inputs and the empty input. Then
--
--   $$\bigl(\exists q:\mathbb N\to\mathbb N\quad
--   R_{W,r}\in\mathrm{ST}^{\Sigma_i^p}[1,q]\bigr)
--   \quad\Longleftrightarrow\quad
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}\ \forall x\in L\quad
--   \operatorname{ValidWitness}_W(x,F(x)).$$
--
--   The game on the left may use any faithful presentation of the same underlying relation. No computability or positivity restriction on the existential query function is needed for this implication; the right-to-left construction uses the constant-one query function. In particular, arbitrary parallel batches in one round provide no additional power for this auxiliary task beyond one query.
--
--   The function on the right must produce exact-length valid witnesses on every positive input, including the empty word when it is positive. Its output on negative inputs is unrestricted. This is a witness-search requirement, rather than an assumption that a decision procedure for $L$ already finds witnesses.
--
--   The characterization is the presentation-independent static boundary of the source's witness-tuple construction. It neither replaces the source's unbounded round function by a constant in the main theorem nor claims a lower bound against arbitrary adaptive students.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p19 (auxiliary relation supplying witnesses for every positive coordinate), p20 (efficient validation and combination of candidate witnesses), Definitions1.1–1.2 pp6–7 (arbitrary faithful presentation and first simultaneous batch), AppendixA pp39–40 (uniform exact input-size fixed points). Derived exact static classification, retaining all hierarchy levels, raw lengths and malformed/empty-input conventions.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.auxiliary_one_round_iff_uniform_positive_witnesses (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    (∃ q : ℕ→ℕ,auxiliaryRelation W r∈ST i (fun _ => 1) q) ↔
      ∃ F : Word→Word,InFP i F ∧ ∀ x,x∈L → ValidWitness W x (F x) := by sorry
