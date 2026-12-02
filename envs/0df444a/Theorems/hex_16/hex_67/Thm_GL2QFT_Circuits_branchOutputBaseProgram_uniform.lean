-- Prove2me | Theorems.hex_16.hex_67.Thm_GL2QFT_Circuits_branchOutputBaseProgram_uniform
-- name    : GL2QFT.Circuits.branchOutputBaseProgram_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T10:38:51.06205+00:00
-- url     : https://prove2.me/theorems/16675f33-5fdf-520a-8c65-a4bc85abc282
-- title:
--   Uniform circuit for the explicit base-field branching-argument program
-- statement:
--   Let $D$ be field data with $q>2$, and write the quadratic defining polynomial as $X^2+uX+v$. For every exponent label $\gamma\in\mathbb Z/(q-1)\mathbb Z$, branch bit $\beta$, and arbitrary $a,b\in\mathbb F_q$, form
--   $$
--   c=1+a,\quad \Delta=c^2-ucb+vb^2,\quad d=\Delta^{q-2},
--   $$
--   $$
--   s=c^{q-2},\quad n_0=1-(c-ub)d,\quad n_1=bd.
--   $$
--   Select the three output field words by
--   $$
--   (S,N_0,N_1)=\begin{cases}
--   (1,1,0),&(a,b)=(1,0)\text{ or }(-1,0),\\
--   (1,n_0,n_1),&\beta=\mathrm{true}\text{ otherwise},\\
--   (s,1,0),&\beta=\mathrm{false}\text{ otherwise}.
--   \end{cases}
--   $$
--   There is a uniform Clifford+$T$ circuit implementing the retained-input transformation
--   $$
--   |\gamma,\beta,a,b\rangle\longmapsto
--   |\gamma,\beta,a,b\rangle\,|\gamma,S;\widetilde\gamma,N_0,N_1\rangle.
--   $$
--   For each requested precision $k$, its Euclidean operator-norm error is at most $2^{-k}$ with clean ancillas outside the declared output registers. The gate count is polynomial in $\log q+k$, and one polynomial-time printer produces the wire count and instruction list from the field-data code and $1^k$.
--
--   This is a circuit statement for the explicit base-field program. Its domain includes every pair $a,b$, with no norm-one or split-ratio promise. The fields are stored by their polynomial coefficients, and $\widetilde\gamma$ is the prescribed lift of the exponent label. The separate correctness theorem restricts this program to the mission's valid branch ratios.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko, M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/html/2608.28573v2, §6, polynomial-basis field models; §6.5.1, Definition 6.17, equations (136)–(137); §6.5.3, Lemma 6.29. The coefficient recipe is a derived implementation of the specified ratios, obtained from the quadratic defining-polynomial relation, rather than a separately numbered formula in the paper.

import Definitions.hex_e8.hex_90.Def_GL2QFT_Circuits_BranchOutputProgram
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchOutputProgram

theorem GL2QFT.Circuits.branchOutputBaseProgram_uniform :
    UniformlyImplementsOn (fun D=>2 < D.q) inputCode outputCode (fun _=>1) := by sorry
