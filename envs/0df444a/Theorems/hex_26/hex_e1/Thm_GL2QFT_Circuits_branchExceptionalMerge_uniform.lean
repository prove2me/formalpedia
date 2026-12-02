-- Prove2me | Theorems.hex_26.hex_e1.Thm_GL2QFT_Circuits_branchExceptionalMerge_uniform
-- name    : GL2QFT.Circuits.branchExceptionalMerge_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T13:30:07.153881+00:00
-- url     : https://prove2.me/theorems/26e15315-577b-5c0a-bf76-93deae5f7213
-- title:
--   Uniform merge of the two exceptional inputs of the quadratic branching map
-- statement:
--   Let $D$ be field data with $q = p^r > 2$, and let $t \in \mathbb{F}_q$ be stored in the tagged polynomial-basis register of §6.4.1: one flag word and $r$ digit words, each of $\lceil \log_2 q^2\rceil$ bits. Define the injective map $\pi_1 : \mathbb{F}_q \to \{0,1\} \times \mathbb{F}_q$ by
--
--   $$
--   \pi_1(t) =
--   \begin{cases}
--   (1,\ 0), & t = 0,\\
--   (0,\ 0), & p \ne 2 \ \text{and}\ t = 1/4,\\
--   (0,\ t), & \text{otherwise.}
--   \end{cases}
--   $$
--
--   The theorem states that a uniform family of circuits over $\{H, S, T, X, \mathrm{CNOT}\}$, of size $\mathrm{poly}(\log q, \log(1/\varepsilon))$ and printed in polynomial time from the code of $D$, implements the isometry
--
--   $$
--   |t\rangle \ \longmapsto\ |\pi_1(t)\rangle
--   $$
--
--   to operator-norm error $\varepsilon$, with all ancillas returned to zero. The output register is a selector qubit followed by the tagged register.
--
--   The inputs $t = 0$ and $t = 1/4$ are exactly those for which $X^2 - X + t$ has the roots $\{0, 1\}$ or a double root. Definition 6.18 sends them to the two Hadamard columns supported on the split and nonsplit rows of ratio one. Merging them onto one register value, with the selector qubit recording which of the two occurred, is the first stage of a circuit for the trivial-character branching map $B_0$: a single Hadamard gate on the selector then produces both exceptional columns.
--
--   **Formalization Note** The matrix is `permMat` of $t \mapsto (\mathrm{decide}(t = 0),\ \text{if } \operatorname{char}\mathbb{F}_q \ne 2 \wedge t = 4^{-1} \text{ then } 0 \text{ else } t)$. In characteristic two the second case does not occur. The input code is `tagCode (.inl t)` and the output code is `boolAppCode` of the same tagged code. The statement is restricted to $q > 2$, like the statement it supports.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49: the exceptional cases t = 0 and t = 1/4 of the quadratic branching map. The displayed statement is an intermediate circuit stage, not a statement of the paper: it is the first factor of the factorization B_0 = Z · G · (H ⊗ 1) · π_1 used in the reduction of GL2QFT.Circuits.branchTrivialChar_uniform.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchExceptionalMerge_uniform :
  UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D (t : D.Fq) => D.tagCode (.inl t))
    (fun D => boolAppCode (fun t : D.Fq => D.tagCode (.inl t)))
    (fun D => permMat fun t : D.Fq =>
      (decide (t = 0), if ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹ then (0 : D.Fq) else t)) := by sorry
