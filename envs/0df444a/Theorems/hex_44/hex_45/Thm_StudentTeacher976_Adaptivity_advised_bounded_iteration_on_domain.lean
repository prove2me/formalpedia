-- Prove2me | Theorems.hex_44.hex_45.Thm_StudentTeacher976_Adaptivity_advised_bounded_iteration_on_domain
-- name    : StudentTeacher976.Adaptivity.advised_bounded_iteration_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:26:58.510451+00:00
-- url     : https://prove2.me/theorems/4445923b-ee7c-5b85-9644-8098c7650038
-- title:
--   Length-uniform advice simulates bounded orbits on a semantic domain
-- statement:
--   Let $i$ be a hierarchy level and let $f$ be a string function in $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$. A fixed polynomial-time preprocessing procedure, on input $x$, produces an iteration count $k(x)$ in unary and an initial word $s(x)$. Let $D$ be any set of inputs and $B$ a polynomial. Assume only on this domain that every relevant intermediate state has polynomial length:
--
--   $$
--   x\in D,\quad 0\le j\le k(x)\quad\Longrightarrow\quad |f^j(s(x))|\le B(|x|).
--   $$
--
--   Then there is a total advised oracle computation $F$ with
--
--   $$
--   F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly},\qquad
--   \forall x\in D\quad F(x)=f^{k(x)}(s(x)).
--   $$
--
--   The program and its polynomial time and advice bounds are fixed before all inputs. One advice string works for every input of a given original length. The domain $D$ need not be decidable or supplied to the algorithm, and no orbit bound or agreement with the untruncated iteration is required outside $D$.
--
--   This clocked simulation principle supports the source's advice-based simulation of interactive computations. It separates semantic correctness on the intended inputs from the requirement that the implementing machine halt within one polynomial clock on every string, including malformed encodings.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp20–21, especially Algorithm1 (advice-based polynomial-time simulation), with the uniform computation requirements of Definition1.2 p7. Derived operational clocking principle generalized to an arbitrary semantic domain; it is not a separately numbered theorem in the source.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_0e.hex_a1.Def_StudentTeacher976_Adaptivity_OracleProtocol
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_bounded_iteration_on_domain (i : ℕ) (f : Word → Word) (hf : InFPAdvice i f)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x ∈ D, ∀ j ≤ (prep x).1, (f^[j] (prep x).2).length ≤ B.eval x.length) :
    ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ x ∈ D, F x = f^[(prep x).1] (prep x).2 := by sorry
