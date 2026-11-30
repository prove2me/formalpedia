-- Prove2me | Theorems.hex_19.hex_6a.Thm_TFIMPhaseDiagram_Classical_Supplement_tilted_ldp
-- name    : TFIMPhaseDiagram.Classical.Supplement.tilted_ldp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T07:27:03.102963+00:00
-- url     : https://prove2.me/theorems/196aac90-eed3-49ef-88a1-fb47832775b3
-- title:
--   Tilted LDP for Curie–Weiss path averages
-- statement:
--   Tilted large deviation principle for the Curie–Weiss path averages.
--
--   Let $b,\eta$ be supercritical ($b,\eta>0$, $\frac b\eta\tanh\eta>1$). Let $\tilde\rho_n$ be the law of the average of $n$ i.i.d. $\nu_\eta$-loops, $F(x)=\frac b2\|x\|^2$, and let $\rho_n$ be the tilt $d\rho_n\propto e^{nF}\,d\tilde\rho_n$. Then $(\rho_n)$ satisfies the large deviation principle in the norm topology of $L^2(S)$, with speed $n$ and rate
--
--   $$J(x)=I(x)-\inf I,\qquad I=\tilde I-F ,$$
--
--   where $\tilde I$ is the Cramér rate (Legendre transform of the loop cumulant). This is the second LDP of Proposition 25, obtained in the source from the Cramér LDP by Varadhan's tilting lemma ($F$ is continuous and bounded on the unit ball, which carries all the $\tilde\rho_n$).
--
--   **Formalization Note** The tilted laws are `tiltedAverageLaw b η` and $J$ is `cwRate b η`. `HasNormLDP` includes lower semicontinuity and nonnegativity of $J$.
-- source:
--   'A computational phase diagram for the transverse field Ising model' (arXiv:2610.02079), Proposition 25, pp. 15-16, eqs. (21)-(22); proof via Cramer's theorem in Banach spaces [24, Theorem 2.3] (P. Eichelsbacher, Cramer's Theorem in Banach Spaces, 1999) and Varadhan's theorem [37, Ch. 3, Exercise 3.9] (Rassoul-Agha and Seppalainen, A course on large deviations).

import Definitions.hex_0e.hex_33.Def_TFIMPhaseDiagram_Classical_Supplement_deviations
open MeasureTheory

namespace TFIMPhaseDiagram.Classical.Supplement
theorem tilted_ldp (b η : ℝ) (h : supercritical b η) :
    HasNormLDP (tiltedAverageLaw b η) (cwRate b η) := by sorry
end TFIMPhaseDiagram.Classical.Supplement
