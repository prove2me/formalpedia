-- Prove2me | Theorems.hex_19.hex_62.Thm_TFIMPhaseDiagram_Classical_Supplement_cramer_ldp
-- name    : TFIMPhaseDiagram.Classical.Supplement.cramer_ldp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T07:27:04.360795+00:00
-- url     : https://prove2.me/theorems/1962b358-9e0c-42c7-b80f-956a732e1d81
-- title:
--   Cramér LDP for averages of loop paths in $L^2$
-- statement:
--   Cramér's theorem for the path averages of the zero-parity loop measure.
--
--   Let $\eta>0$, let $\nu_\eta$ be the zero-parity loop measure viewed as a probability measure on the Hilbert space $L^2(S)$, $S=[0,1)$, and let $\tilde\rho_n$ be the law of the average $\bar\sigma=\frac1n\sum_{i=1}^n\sigma_i$ of $n$ i.i.d. samples $\sigma_i\sim\nu_\eta$. Then $(\tilde\rho_n)_{n\ge1}$ satisfies the large deviation principle in the norm topology of $L^2(S)$, with speed $n$ and rate function
--
--   $$\tilde I(x)=\sup_{\lambda\in L^2(S)}\big(\langle\lambda,x\rangle-\Lambda_{\nu_\eta}(\lambda)\big),\qquad \Lambda_{\nu_\eta}(\lambda)=\log\mathbb E_{\sigma\sim\nu_\eta}e^{\langle\lambda,\sigma\rangle}.$$
--
--   In addition, $\tilde I$ is lower semicontinuous and nonnegative. This is the first LDP of Proposition 25 of the TFIM phase-diagram paper, obtained there from Cramér's theorem in separable Banach spaces, since $\nu_\eta$ is supported in the unit ball.
--
--   **Formalization Note** `HasNormLDP` packages lower semicontinuity, nonnegativity and the LDP (`ReflectedRWLDP.SamplePath.SatisfiesLDP`, metric `edist`) for the sequence indexed by $k\mapsto k+1$. The rate is the extended-real Legendre transform `cramerRate η`.
-- source:
--   'A computational phase diagram for the transverse field Ising model' (arXiv:2610.02079), Proposition 25, pp. 15-16, eqs. (21)-(22); proof via Cramer's theorem in Banach spaces [24, Theorem 2.3] (P. Eichelsbacher, Cramer's Theorem in Banach Spaces, 1999) and Varadhan's theorem [37, Ch. 3, Exercise 3.9] (Rassoul-Agha and Seppalainen, A course on large deviations).

import Definitions.hex_0e.hex_33.Def_TFIMPhaseDiagram_Classical_Supplement_deviations
open MeasureTheory

namespace TFIMPhaseDiagram.Classical.Supplement
theorem cramer_ldp (η : ℝ) (hη : 0 < η) : HasNormLDP (averageLaw η) (cramerRate η) := by sorry
end TFIMPhaseDiagram.Classical.Supplement
