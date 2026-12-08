-- Prove2me | Theorems.hex_3a.hex_2a.Thm_TCS500_Atlas_TCS7321
-- name    : TCS500.Atlas.TCS7321
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:27.741202+00:00
-- url     : https://prove2.me/theorems/3a2ac46e-fb29-58e4-96d5-76c4a6bcf83a
-- title:
--   \(\mathrm{P}_{\mathbb R}\) versus \(\mathrm{NP}_{\mathbb R}\) (TCS-7321)
-- statement:
--   Is
--
--
--   $$
--   \mathrm{P}_{\mathbb R}=\mathrm{NP}_{\mathbb R}
--   $$
--
--
--   in the unit-cost Blum–Shub–Smale model over the ordered real field, with arbitrary real inputs and arbitrary finitely many fixed real machine constants? Equivalently, does every set of finite real tuples with polynomial-length real witnesses checkable in polynomial BSS time have a deterministic polynomial-time BSS decider? The decider and its finite constants may depend on the set, but must be fixed for all input lengths.
--
--   The input domain is the disjoint union $\mathbb R^{*}=\bigsqcup_{n\ge0}\mathbb R^{n}$. An input is a tuple $x=(x_1,\ldots,x_n)$; its size is its dimension $n$, independent of the magnitudes, precision or computability of its coordinates. Length is supplied as part of the input convention. Distinct tuple lengths remain distinct even when trailing coordinates are zero.
--
--   A deterministic BSS machine has a finite control graph and real registers, initially containing the input and zeros elsewhere, with a fixed finite set of real constants including 0 and 1. Constants may be transcendental or uncomputable; there is no requirement for finite binary descriptions of their values. The same program and constants serve all inputs and all dimensions. Each arithmetic instruction adds, subtracts, multiplies or divides two stored reals, or loads a fixed machine constant; a division is allowed only with nonzero denominator. A branch tests equality to zero or order relative to zero, exactly. Copies, control steps and register shifts each have unit cost, as do arithmetic operations and tests. Accepting and rejecting states output the bits 1 and 0.
--
--   For a concrete standard register convention, use a doubly infinite sequence of real registers with finite support at every finite time. Ordinary arithmetic, copy and test instructions refer to finitely many fixed register offsets in the program. A shift moves the sequence one position left or right, giving access to arbitrary input coordinates over time. Initially register 0 holds $n$, registers 1 through $n$ hold the input, and the others hold zero. The verifier input similarly records the two lengths and the two tuples in adjacent registers. This is the ordinary shift-register presentation of BSS computation, polynomially equivalent to the source's restricted copy-address presentation. Division by zero is treated as rejection, so a proposed decider must still meet correctness and totality on every input. There is no primitive floor, digit extraction, transcendental-function evaluation, square root, oracle or random instruction. An arithmetic step costs one even when its value would need arbitrarily many bits in a discrete representation.
--
--   For $L\subseteq\mathbb R^{*}$, membership in $\mathrm{P}_{\mathbb R}$ means that there exist one such deterministic machine $M$ and constants $C,d\in\mathbb N$, with $C\ge1$, such that, for every $n\ge0$ and $x\in\mathbb R^n$, it halts within $C(n+1)^d$ steps and accepts exactly when $x\in L$.
--
--   Membership in $\mathrm{NP}_{\mathbb R}$ means that there are one deterministic BSS verifier $V$ and fixed polynomial bounds $p,q:\mathbb N\to\mathbb N$ such that $V(x,y)$ halts within $q(n)$ steps for every $x\in\mathbb R^n$ and every real tuple $y$ of length at most $p(n)$, and
--
--
--   $$
--   x\in L\quad\Longleftrightarrow\quad\exists m\le p(n)\;\exists y\in\mathbb R^m:\ V(x,y)=1.
--   $$
--
--
--   The time bound depends on $n$, not on the coordinate values; polynomial bounds may be written as $C(n+1)^d$. A padded fixed witness length gives the same class. No-instance inputs must be rejected for every permitted witness. The witness contains arbitrary exact reals, not just rationals or finite strings. The verifier's constants and polynomial bounds may depend on $L$, but not on $x$, $n$ or the witness. Equality of classes quantifies over every such $L$, with no promise on input coordinates.
--
--   The notation $\mathrm{P}_{\mathbb R}^{0}$ restricts the machine constants to 0 and 1. The Boolean part of a class restricts its input tuples to coordinates in $\{0,1\}$; write it as $\mathrm{BP}(\cdot)$. These are different restrictions from the full target. In particular, $\exists\mathbb R=\mathrm{BP}(\mathrm{NP}_{\mathbb R}^{0})$ concerns finitely encoded problems, while this card retains all real tuples and arbitrary fixed real constants. Neither finite-precision computation nor bit-cost arithmetic is the model being compared.
--
--   For the cited discrete comparison, PosSLP asks whether a finite arithmetic straight-line program, starting from 0 and 1 and using addition, subtraction and multiplication, outputs a positive integer. Such a program is an explicitly listed acyclic sequence of operations on earlier values. $\mathrm{P}^{\mathrm{PosSLP}}$ is ordinary polynomial-time Turing computation with a unit-cost yes/no oracle for this language; $/\mathrm{poly}$ permits an additional polynomial-length advice string depending only on input length. The counting hierarchy is the union of the levels $\mathrm C_0\mathrm{P}=\mathrm{P}$ and $\mathrm C_{k+1}\mathrm{P}=\mathrm{PP}^{\mathrm C_k\mathrm{P}}$, where PP uses a strict majority of the computation paths of a polynomial-time nondeterministic binary machine.
--
--   Provide a complete proof checked in Lean of the stated class equality or its negation in this precise full BSS model. A positive answer must establish a uniform polynomial-time BSS decider for every language having the defined verifier, allowing a different fixed program and finite constants for each language. A negative answer must establish some $L\in\mathrm{NP}_{\mathbb R}\setminus\mathrm{P}_{\mathbb R}$, ruling out every polynomial-time deterministic BSS decider even with arbitrary finite real constants. A result only for constant-free machines, only for Boolean inputs, with extra oracle operations, or under an unproved complexity assumption does not alone prove the full unconditional target. All decisions are exact; numerical approximation tolerance does not apply.
-- source:
--   TCS-7321, \(\mathrm{P}_{\mathbb R}\) versus \(\mathrm{NP}_{\mathbb R}\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7321. Klaus Meer; Christian Michaux A survey on real structural complexity theory, Bulletin of the Belgian Mathematical Society 4 (1997), 113–148; §2.1, Definitions 2.1, 2.4 and 2.5 and the following open question; §2.2, Theorem 2.9. Full text checked through the EMIS mirror. https://www.emis.de/journals/BBMS/Bulletin/bul971/meer.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Algebra.lean (TCS500.Full.D.bssEq).

import Definitions.hex_93.hex_6b.Def_TCS500_D_Analysis

theorem TCS500.Atlas.TCS7321 :
    TCS500.Full.D.bssEq := by sorry
