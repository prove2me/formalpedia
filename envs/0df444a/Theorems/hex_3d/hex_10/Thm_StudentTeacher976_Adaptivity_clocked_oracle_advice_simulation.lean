-- Prove2me | Theorems.hex_3d.hex_10.Thm_StudentTeacher976_Adaptivity_clocked_oracle_advice_simulation
-- name    : StudentTeacher976.Adaptivity.clocked_oracle_advice_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:32:57.271525+00:00
-- url     : https://prove2.me/theorems/3d101fd1-ae45-579c-88da-189914fcc9ec
-- title:
--   Clocked oracle simulation with polynomial advice
-- statement:
--   Fix a hierarchy level $i\ge0$ and a Boolean oracle $O$. Suppose a word function $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ implements its answers:
--
--   $$
--   \forall q:\ \operatorname{firstbit}(F(q))=O(q),
--   $$
--
--   where an empty output has first bit zero. Let $M$ be any fixed native oracle machine and let $p$ be a polynomial clock. Both its clocked decision bit and its clocked output are computable in the same advised oracle class:
--
--   $$
--   x\longmapsto [\operatorname{result}_M^O(x,p(|x|))],\qquad
--   x\longmapsto\operatorname{output}_M^O(x,p(|x|))
--   \quad\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.
--   $$
--
--   The decision bit is zero when the clock expires without a halting result. No halting hypothesis on $M$ is required. Each resulting function has a globally fixed program, clock, and polynomial advice bound. Advice is indexed only by the original input length, even though the simulated oracle queries have different lengths.
--
--   This native substitution theorem implements a computationally supplied advised oracle. It assumes the implementation of $O$ and makes no claim that an arbitrary teacher or oracle has one.
-- source:
--   Gottesman, CMSC858L Spring2023 Lecture9, §9.4 p.4, polynomial oracle substitution and P^P=P, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf. Native fixed-clock version with polynomial advice, obtained by the same substitution argument and bounded advice tables. Mission context: Ježil–Tsintsilidas, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2p7 and §3.1Algorithm1p21 fixed uniform oracle students and length-uniform advice.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.clocked_oracle_advice_simulation (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (hFspec : ∀ q,(F q).headD false=O q) (M : OTM) (p : Polynomial ℕ) :
    InFPAdvice i (fun x : Word => [(M.result O x (p.eval x.length)).getD false]) ∧
      InFPAdvice i (fun x : Word => M.output O x (p.eval x.length)) := by sorry
