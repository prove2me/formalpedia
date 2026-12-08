-- Prove2me | Theorems.hex_3f.hex_aa.Thm_TCS500_Atlas_TCS0021
-- name    : TCS500.Atlas.TCS0021
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:22.730641+00:00
-- url     : https://prove2.me/theorems/3faa762f-f25f-548c-8925-7f13f3324cd0
-- title:
--   NP versus P/poly (TCS-0021)
-- statement:
--   Is $\mathrm{NP}\nsubseteq\mathrm{P/poly}$? More explicitly, does there exist one language $L\in\mathrm{NP}$ such that
--
--   $$
--   \forall C,k,n_0\in\mathbb Z_{\geq1}\ \exists n\geq n_0:\quad\operatorname{CC}_{\mathrm{DM}}(L_n)>C(n+1)^k,
--   $$
--
--    where $n$ is an integer, $L_n$ is the characteristic function of $L$ on $n$-bit strings and $\operatorname{CC}_{\mathrm{DM}}$ is minimum Boolean circuit size in the model below?
--
--   Use the shared definitions of [NP and the characteristic functions $L_n$](https://vaclavrozhon.github.io/atlas/definitions.html#p-np), [P/poly](https://vaclavrozhon.github.io/atlas/definitions.html#advice), and [Boolean circuits](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits). The minimum size is $\operatorname{CC}_{\mathrm{DM}}(L_n)$: binary AND/OR and unary NOT gates count, while constants, inputs and wires are free. Circuits compute every $n$-bit membership value exactly and may be chosen independently at each length, including $n=0$.
--
--   The NP verifier is one uniform deterministic polynomial-time bit algorithm with polynomial-length witnesses. Use an explicit pair encoding such as $1^{|x|}0xy$; malformed pair encodings are rejected. The verifier and bounds are fixed for the language, and the verifier halts on all pairs. The circuit family has no uniform generation requirement.
--
--   The language $L$ is chosen before the universal quantifiers over circuit bounds. It cannot change with $k$, $C$ or $n_0$. Exceeding each bound at arbitrarily large lengths suffices; the conjecture does not demand exceeding it at every sufficiently large length. Conversely, if a polynomial bound holds except at finitely many lengths, enlarging its constant covers those lengths too, so this formulation is exactly noncontainment in $\mathrm{P/poly}$.
--
--   Provide a complete Lean-verified proof of the noncontainment proposition or of its negation $\mathrm{NP}\subseteq\mathrm{P/poly}$. A separation must supply one NP language that escapes every polynomial circuit-size bound with the quantifier order stated above. Different languages for different exponents are insufficient. To establish containment, prove that every NP language has a polynomial-size nonuniform family; equivalently, polynomial-size circuits for one NP-complete language such as SAT at all input lengths suffice. No efficient or computable circuit generator is required. Lower bounds for circuits with extra depth or gate restrictions, or for a language only known to lie in a larger class than NP, do not alone settle the target.
-- source:
--   TCS-0021, NP versus P/poly, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0021. Avi Wigderson Mathematics and Computation, Draft dated 27 March 2018, §5.2 Definition 5.2, Theorem 5.3, Conjecture 5.4, Theorem 5.5 and §5.2.1, printed/PDF pp.64–65, full passages checked. The separate imported 2019 textbook note is preserved with its own edition locator. https://www.math.ias.edu/files/mathandcomp.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS0021).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS0021 :
    AtlasA.TCS0021 := by sorry
