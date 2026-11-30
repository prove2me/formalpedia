-- Prove2me | Theorems.hex_27.hex_d2.Thm_StudentTeacher976_Adaptivity_quantitative_disjoint_full_teacher_executions
-- name    : StudentTeacher976.Adaptivity.quantitative_disjoint_full_teacher_executions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:27:42.907859+00:00
-- url     : https://prove2.me/theorems/27d2b977-2ca8-52f9-9210-fb7eae8dac76
-- title:
--   A quantitative disjoint packing of full teacher runs
-- statement:
--   Assume
--
--   $$\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   There is one language $L\in\Sigma_{i+1}^p$ with witness presentation $W$ that has the following property. Fix any positive polynomially bounded width function $\kappa$, any admissible parallel query budget $q$, and an advised uniform tuple student shaped at those widths and raw sizes $n\kappa(n)$. Fix a polynomially bounded threshold $b(n)\ge\kappa(n)-1$ and exceptional lists $E_n$ of polynomially bounded cardinality.
--
--   At arbitrarily large positive lengths $n$, there are a positive $n$-bit universe $U$ avoiding $E_n$, with $|U|>b(n)$, and a pairwise disjoint family $\mathcal F$ of $\kappa(n)$-element subsets of $U$ such that every member has a full actual fixed-teacher trace and
--
--   $$\left\lfloor\frac{|U|}{2\kappa(n)^2}\right\rfloor\le|\mathcal F|.$$
--
--   This gives a quantitative disjoint packing inside one positive universe. Choosing the residual threshold as a sufficiently large polynomial recovers packings exceeding any prescribed polynomial target. The student need not satisfy a winning premise; the statement concerns its actual canonical teacher runs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp19–21, hard-language selection, good-pair incidence averaging and advice contradiction. Quantitative packing strengthening via full-run density and uniform-hypergraph incidence counting. Reuses Prove2Me HSElemKernel.packing_eq_1 (theorem b964cb12-790a-48ac-a683-e9ed1bf0c78e) through the existing finite-universe packing-or-hitting-set interface.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Mathlib.Data.Finset.Pairwise
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.quantitative_disjoint_full_teacher_executions (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i) :
    ∃ (L : Language) (W : WitnessPresentation i L), L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀ (κ : ℕ → ℕ) (e : ℕ),
        (∀ n : ℕ, 0 < n → 0 < κ n ∧ κ n ≤ (n+1)^e) →
      ∀ (q : ℕ → ℕ), AdmissibleQueries q → ∀ (f : TupleStudent),
        (∃ F : Word → Word, InFPAdvice i F ∧
          ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
            F (tup [tup X,List.replicate (t+1) true,
              tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) →
        (∀ n : ℕ, 0 < n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀ (b : ℕ → ℕ) (B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (U : Finset Word) (F : Finset (Finset Word)),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ U, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < U.card ∧
        (F : Set (Finset Word)).PairwiseDisjoint id ∧
        (∀ T ∈ F, T ⊆ U ∧ T.card = κ n ∧
          (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length = κ n) ∧
        U.card/(2*(κ n)^2) ≤ F.card := by sorry
