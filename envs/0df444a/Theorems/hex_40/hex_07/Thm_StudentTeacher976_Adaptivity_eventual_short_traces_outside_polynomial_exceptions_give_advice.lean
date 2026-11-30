-- Prove2me | Theorems.hex_40.hex_07.Thm_StudentTeacher976_Adaptivity_eventual_short_traces_outside_polynomial_exceptions_give_advice
-- name    : StudentTeacher976.Adaptivity.eventual_short_traces_outside_polynomial_exceptions_give_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:34:59.858987+00:00
-- url     : https://prove2.me/theorems/4007c479-4616-5502-9ce4-6364b7e28a84
-- title:
--   Short executions outside polynomial input exceptions suffice for advised decision
-- statement:
--   Let $W$ present a language $L$ by bounded witnesses at level $i$, let $r,q$ be admissible resources, and fix a threshold $N$. Let one polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program realize a tuple student $f$ globally.
--
--   For each length $n$, choose an exceptional list $B_n$ of words, with one polynomial $p$ satisfying
--
--   $$
--   |B_n|\le p(n)\quad\text{for all }n.
--   $$
--
--   For positive $n\ge N$ and $k=r(nk)>0$, assume the source shape condition. Require short actual fixed-teacher runs only for positive $k$-element sets that avoid the exceptional list:
--
--   $$
--   \left[\forall a\in V:\ |a|=n,\ a\in L,\ a\notin B_n\right],\quad |V|=k
--   \quad\Longrightarrow\quad
--   \bigl|\operatorname{Trace}_W(f,q(nk),\operatorname{sort}(V);k)\bigr|<k.
--   $$
--
--   Assume also one constant $d$ such that for every positive $n\ge N$, some positive $k\le(n+1)^d$ satisfies $k=r(nk)$. Then
--
--   $$
--   L\in\Delta_{i+1}^p/\mathrm{poly}.
--   $$
--
--   The exceptional lists need not be computable or consist of words of length $n$; only their polynomial count is required. They may contain negative inputs. This is a robustness form of the source advice implication: polynomially many exceptional vertices per length and finitely many exceptional lengths can be repaired by original-level advice.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21, positive-set good-pair covering, polynomial residual and Algorithm1; AppendixA pp39–40, exact fixed-point size conversion. Derived robustness form obtained by applying the same source cover to positive inputs outside polynomial-count exceptional lists and repairing those additional exceptions with advice.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.eventual_short_traces_outside_polynomial_exceptions_give_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (N : ℕ) (B : ℕ→List Word) (p : Polynomial ℕ)
    (hB : ∀n,(B n).length≤p.eval n) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ,0<n → N≤n → 0<k → k=resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      (∀V : Finset Word,(∀a∈V,a∈positiveInputs W n ∧ a∉B n) → V.card=k →
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length<k))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → N≤n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by sorry
