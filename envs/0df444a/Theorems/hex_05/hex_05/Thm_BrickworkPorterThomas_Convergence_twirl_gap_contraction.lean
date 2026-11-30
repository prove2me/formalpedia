-- Prove2me | Theorems.hex_05.hex_05.Thm_BrickworkPorterThomas_Convergence_twirl_gap_contraction
-- name    : BrickworkPorterThomas.Convergence.twirl_gap_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:04.900139+00:00
-- url     : https://prove2.me/theorems/05053bf0-1b6d-5acb-b6cb-d875c3e02337
-- title:
--   Brickwork moment operators contract at a k-independent rate
-- statement:
--   Let $n=2M\ge 2$, $k\ge 0$ and $l\ge 0$. With $T_\nu$ the natural matrix of the $k$-fold twirl of a law $\nu$,
--
--   $$
--   \big\|T_{\mathcal C(l)}-T_{\mu_H}\big\|_{\mathrm{op}}\le\big(1-2^{-53}\big)^{\lfloor l/2\rfloor}.
--   $$
--
--   Two consecutive periodic brickwork layers have moment operator $P_{\mathrm{wrap}}\,\Pi_{\mathrm{odd}}\,\Pi_{\mathrm{even}}$, a product of local Haar projectors; its distance to the Haar projector is at most that of the open-boundary brickwork step, which is below $1-2^{-53}$ by the constant spectral gap of Baer and Haah ([BH26], cited as the source of Theorem 2.5). Since the Haar projector is absorbed by every factor, the distance after $t$ double layers is the $t$-th power.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 2.5 (p. 5) via [BH26], arXiv:2607.20919

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem twirl_gap_contraction (M l k : ℕ) (hM : 1 ≤ M) :
    ‖Matrix.toEuclideanCLM (n := (Fin k → Bits (2 * M)) × (Fin k → Bits (2 * M))) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff (circuitLaw M l) k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw (2 * M)) k xy.1 xy.2 ab.1 ab.2)‖ ≤
      (1 - 1 / (2 : ℝ) ^ 53) ^ (l / 2) := by sorry

end BrickworkPorterThomas.Convergence
