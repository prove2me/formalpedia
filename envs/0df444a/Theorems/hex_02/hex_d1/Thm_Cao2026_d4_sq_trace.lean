-- Prove2me | Theorems.hex_02.hex_d1.Thm_Cao2026_d4_sq_trace
-- name    : Cao2026.d4_sq_trace
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:38.273489+00:00
-- url     : https://prove2.me/theorems/02d1d9e9-8cfb-5ec7-ba5a-e32829962e0b
-- title:
--   The second power trace of $D_4$ is $117/50$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **A power trace for Lemma 2.1.** The matrix $D_4=A_4/20$ of Cao (2026), equation (1), has spectrum $1$, $(\sqrt{209}-3)/20$, $1/2$, $(-\sqrt{209}-3)/20$ (Lemma 2.1; `Cao2026.lemma21_order` and `Cao2026.lemma21_spectrum` are the platform's forms of that computation). The sum of the squares of these four numbers is $117/50$: the two irrational squares contribute $(209-6\sqrt{209}+9)/400+(209+6\sqrt{209}+9)/400=109/100$, and $1+1/4+109/100=117/50$.
--
--   This variation asserts the corresponding matrix identity directly:
--
--   $$\operatorname{tr}(D_4^2)=\frac{117}{50}.$$
--
--   Power traces are the coordinates in which doubly-stochastic and symmetric realisations of a spectrum are separated, so the identity is the form downstream spectral arguments quote. A disproof is a finite rational computation of the $4\times4$ matrix square $D_4^2$ and its trace.
--
--   **Formalization Note.** `D4` is that of `Definitions.Def_Cao2026_Defs`; the trace is `Matrix.trace` over $\mathbb{R}$.
--
--   **Why this is a variation.** Why this is a variation. December 2026 proved the eigenvalue order bounds for $D_4$; this poses the second power trace — the next symmetric function of the same spectrum — as a standalone rational identity.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Variation on Cao2026.lemma21_order / Cao2026.lemma21_spectrum (Cao 2026, arXiv:2612.07048, Lemma 2.1), Definitions.Def_Cao2026_Defs. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

/-- The second power trace of $D_4$: $\operatorname{tr}(D_4^2) = 117/50$, the
sum of the squares of the spectrum $1, \frac{\sqrt{209}-3}{20}, \frac12,
\frac{-\sqrt{209}-3}{20}$ of Lemma 2.1. -/
theorem d4_sq_trace : (D4 ^ 2).trace = 117 / 50 := by sorry

end Cao2026
