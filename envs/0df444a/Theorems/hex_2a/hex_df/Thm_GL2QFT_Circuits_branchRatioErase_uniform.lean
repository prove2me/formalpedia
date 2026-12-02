-- Prove2me | Theorems.hex_2a.hex_df.Thm_GL2QFT_Circuits_branchRatioErase_uniform
-- name    : GL2QFT.Circuits.branchRatioErase_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T14:30:24.947211+00:00
-- url     : https://prove2.me/theorems/2adfa9cc-136c-5de2-9484-ebb88b2ac949
-- title:
--   Uniform erasure of the parameter $t = \rho/(1+\rho)^2$ next to a branch row
-- statement:
--   Let $D$ be field data with $q = p^r > 2$, and let $\mathbb{F}_{q^2} = \mathbb{F}_q[Y]/(F)$. Consider the pairs $((f, \rho), t)$ with $f \in \{0,1\}$, $\rho \in \mathbb{F}_{q^2}$ and $t \in \mathbb{F}_q$ such that
--
--   $$
--   \rho = 1 \ \text{and}\ t = 0, \qquad\text{or}\qquad \rho \ne 1 \ \text{and}\ t\,(1+\rho)^2 = \rho .
--   $$
--
--   In such a pair the parameter $t$ is determined by $\rho$.
--
--   The theorem states that a uniform family of circuits over $\{H, S, T, X, \mathrm{CNOT}\}$, of size $\mathrm{poly}(\log q, \log(1/\varepsilon))$ and printed in polynomial time from the code of $D$, implements
--
--   $$
--   |f, \rho\rangle\,|t\rangle \ \longmapsto\ |f, \rho\rangle
--   $$
--
--   on all such pairs, to operator-norm error $\varepsilon$: the register of $t$ and all ancillas return to zero, and the row register is unchanged.
--
--   The row register is the flag bit followed by the two $\mathbb{F}_q$-coordinates of $\rho$ in the basis $1, Y$, and $t$ is stored in the tagged polynomial-basis register of §6.4.1.
--
--   This is the last stage of a circuit for the quadratic branching map $B_\gamma$ of Definition 6.18. If $x$ is a root of $X^2 - X + t$ with ratio $\rho = x/(1-x)$, then $t = x(1-x) = \rho/(1+\rho)^2$, and the ratio $\rho = 1$ is paired with $t = 0$, as in the exceptional column $t = 0$ of Definition 6.18. Erasing $t$ leaves only the row of $B_\gamma$.
--
--   **Formalization Note** The index set is `RatioParam D` and the input layout is `ratioParamCode`, both from the definition `GL2QFT_Circuits_BranchRootRatio`; the output code is `boolAppCode (fq2Code D)` of the row. The implemented matrix is the identity on `RatioParam D`, with different input and output codes.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49: the rows of the quadratic branching map indexed by ratios of roots. The displayed statement is an intermediate circuit stage, not a statement of the paper: it is the final uncomputation used in the reduction of GL2QFT.Circuits.branchRootRatio_uniform.

import Definitions.hex_1a.hex_62.Def_GL2QFT_Circuits_BranchRootRatio

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchRatioErase_uniform :
  UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D (p : RatioParam D) => ratioParamCode D p.val)
    (fun D (p : RatioParam D) => boolAppCode (fq2Code D) p.val.1)
    (fun _ => 1) := by sorry
