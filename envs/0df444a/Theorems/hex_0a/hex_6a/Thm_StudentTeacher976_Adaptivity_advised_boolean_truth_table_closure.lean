-- Prove2me | Theorems.hex_0a.hex_6a.Thm_StudentTeacher976_Adaptivity_advised_boolean_truth_table_closure
-- name    : StudentTeacher976.Adaptivity.advised_boolean_truth_table_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:44:57.942707+00:00
-- url     : https://prove2.me/theorems/0a6afbb9-8521-5cec-82e7-656c6745fb46
-- title:
--   Fixed Boolean truth tables preserve polynomial-advice oracle computation
-- statement:
--   Fix a hierarchy level $i$, any binary Boolean truth table $b$, and string-valued functions $F,G$ in $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$. Reading their first bits with default false, the exact single-bit combination also belongs to the same advised function class:
--
--   $$x\longmapsto [b(\operatorname{head}(F(x),\mathrm{false}),\operatorname{head}(G(x),\mathrm{false}))]\ \in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}.$$
--
--   The table and the realizing programs are fixed before all inputs. Each original function has one polynomially bounded advice word for each input length; the combination preserves this length-uniform convention. This includes conjunction, disjunction and exclusive-or, as used to combine table lookup with a simulation or to correct its error bit.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p21 Algorithm1, combining advice lookup with the student simulations; general fixed-truth-table closure of these decision bits. Operational supporting specialization to exclusive-or gives the polynomial-exception error-bit repair used by the mission advice development.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_boolean_truth_table_closure (i : ℕ) (b : Bool → Bool → Bool) (F G : Word → Word)
    (hF : InFPAdvice i F) (hG : InFPAdvice i G) :
    InFPAdvice i (fun x => [b ((F x).headD false) ((G x).headD false)]) := by sorry
