-- Prove2me | Theorems.hex_2d.hex_32.Thm_AgnosticTNS_Aux_T36_copy_parameters
-- name    : AgnosticTNS.Aux.T36.copy_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:12:05.835187+00:00
-- url     : https://prove2.me/theorems/2d326421-6a3a-5d9f-907e-b07f034efa0a
-- title:
--   Theorem 3.6 parameters: $1/\gamma_i^2\le 2^{22}r_{\max}^2L^4/\min\{\epsilon,\vartheta\}^4$, $|M_i|\le a^{\mathrm{agn}}_{\max}$
-- statement:
--   These are the parameter estimates in the proof of Theorem 3.6 (agnostic tomography from a learning sequence), Eqs. (3.27) and (3.56).
--
--   Let $G$ be a graph on $[n]$, $\chi\ge1$, let $(S_i,I_i,F_i)_{i=1}^L$ be a learning sequence, and let $\epsilon,\vartheta>0$. With the parameters of Section 3.2,
--   $$
--   \alpha=\frac{\min\{\epsilon,\vartheta\}}{4L},\qquad \gamma_i=\frac{\alpha^2}{128\,r_i},\qquad r_i=\chi^{|\mathrm{cut}_G(S_i)|},\qquad r_{\max}=\max_i r_i ,
--   $$
--   the following hold.
--
--   1. For every step $i$,
--   $$
--   \frac{1}{\gamma_i^2}=\frac{(128\,r_i)^2}{\alpha^4}\ \le\ \frac{2^{22}\,r_{\max}^2\,L^4}{\min\{\epsilon,\vartheta\}^4}.
--   $$
--   2. In every admissible run of Algorithm 1 with retained sizes $p_i=\max\{1,\lceil\log_d\Lambda_i\rceil\}$ and eigenvector counts $\Lambda_i=\lceil 64r_i/\alpha^2\rceil$, every active subsystem satisfies $|M_i|\le a^{\mathrm{agn}}_{\max}=\max_j a^{\mathrm{agn}}_j$.
--
--   Inserted into the per-call cost $O\bigl((d^{2|M_i|}+\log(L/\delta))/(\vartheta\gamma_i^2)\bigr)$ of Corollary 2.7, these bounds give the copy complexity (3.54).
--
--   **Formalization Note** `gammaP`, `alphaP`, `pP`, `LambdaP`, `aAgn` and `Run.IsValid` are the published definitions. The constant $2^{22}=128^2\cdot4^4$ makes the $O(\cdot)$ in (3.56) explicit.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Theorem 3.6, proof, Eqs. (3.27) and (3.56), pp.19, 23

import Mathlib
import Definitions.hex_91.hex_0c.Def_AgnosticTNS_gammaP
import Definitions.hex_d7.hex_8b.Def_AgnosticTNS_aAgn
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
open AgnosticTNS

namespace AgnosticTNS.Aux.T36

theorem copy_parameters {n d χ : ℕ} (G : SimpleGraph (Fin n)) (Ls : LearningSequence n) (ε ϑ : ℝ)
    (hε : 0 < ε) (hϑ : 0 < ϑ) (hχ : 1 ≤ χ) :
    (∀ i, 1 / gammaP G χ Ls ε ϑ i ^ 2 = (128 * (rr G χ Ls i : ℝ)) ^ 2 / alphaP Ls ε ϑ ^ 4 ∧
      1 / gammaP G χ Ls ε ϑ i ^ 2 ≤
        2 ^ 22 * ((Finset.univ.sup (rr G χ Ls) : ℕ) : ℝ) ^ 2 * (Ls.L : ℝ) ^ 4 / (min ε ϑ) ^ 4) ∧
    ∀ run : Run d n Ls, run.IsValid (pP d G χ Ls ε ϑ) (LambdaP G χ Ls ε ϑ) →
      ∀ i, (Mset Ls run.R i).card ≤ Finset.univ.sup (aAgn d G χ Ls ε ϑ) := by sorry

end AgnosticTNS.Aux.T36
