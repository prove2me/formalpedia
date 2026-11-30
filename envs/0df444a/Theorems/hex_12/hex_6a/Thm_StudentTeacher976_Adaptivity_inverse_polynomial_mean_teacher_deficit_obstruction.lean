-- Prove2me | Theorems.hex_12.hex_6a.Thm_StudentTeacher976_Adaptivity_inverse_polynomial_mean_teacher_deficit_obstruction
-- name    : StudentTeacher976.Adaptivity.inverse_polynomial_mean_teacher_deficit_obstruction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:07:32.169453+00:00
-- url     : https://prove2.me/theorems/126ae6eb-a77b-502f-896b-be895e2aaf5e
-- title:
--   Hard languages force arbitrarily small mean teacher deficits
-- statement:
--   Assume
--
--   $$\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   There is one language $L\in\Sigma_{i+1}^p$ with a witness presentation $W$, chosen before all parameters below, with the following property.
--
--   Choose any positive polynomially bounded tuple-width function $\kappa$, any admissible polynomial query budget $q$, and any advised uniform tuple student $f$ shaped at width $\kappa(n)$ and raw size $n\kappa(n)$. Choose any positive polynomially bounded denominator $\sigma(n)$, any polynomially bounded threshold $b(n)\ge\kappa(n)-1$, and any exceptional lists $E_n$ of polynomially bounded cardinality.
--
--   At arbitrarily large positive lengths $n$, there is a finite set $V$ of positive $n$-bit words avoiding $E_n$, with $|V|>b(n)$, such that
--
--   $$\sigma(n)\sum_{\substack{T\subseteq V\\|T|=\kappa(n)}}\bigl(\kappa(n)-|\operatorname{trace}(T)|\bigr)<\binom{|V|}{\kappa(n)}.$$
--
--   Thus the average actual trace deficit on the $\kappa(n)$-element subsets is smaller than $1/\sigma(n)$. The width choices require only polynomial bounds, so applications may select any polynomially bounded exact source fixed-point sequence. The conclusion concerns actual canonical fixed-teacher runs; no winning assumption is imposed on the student.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp19–21, choosing a hard Sigma language and deriving polynomial advice from good-pair covers. Quantitative contrapositive of the generalized inverse-polynomial mean-deficit advice argument, robust to polynomial-count vertex exceptions and polynomially bounded width sequences.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical

theorem StudentTeacher976.Adaptivity.inverse_polynomial_mean_teacher_deficit_obstruction (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i) :
    ∃ (L : Language) (W : WitnessPresentation i L), L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀ (κ : ℕ → ℕ) (e : ℕ),
        (∀ n : ℕ, 0 < n → 0 < κ n ∧ κ n ≤ (n+1)^e) →
      ∀ (q : ℕ → ℕ), AdmissibleQueries q → ∀ (f : TupleStudent),
        (∃ F : Word → Word, InFPAdvice i F ∧
          ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
            F (tup [tup X,List.replicate (t+1) true,
              tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) →
        (∀ n : ℕ, 0 < n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀ (σ b : ℕ → ℕ) (p B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → 0 < σ n ∧ σ n ≤ p.eval n) →
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (V : Finset Word),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ V, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < V.card ∧
        σ n * (∑ T ∈ V.powersetCard (κ n),
          (κ n-(fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length)) < V.card.choose (κ n) := by sorry
