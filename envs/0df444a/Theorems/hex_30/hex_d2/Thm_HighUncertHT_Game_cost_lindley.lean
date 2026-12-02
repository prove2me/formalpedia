-- Prove2me | Theorems.hex_30.hex_d2.Thm_HighUncertHT_Game_cost_lindley
-- name    : HighUncertHT.Game.cost_lindley
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:37:42.309789+00:00
-- url     : https://prove2.me/theorems/30d21907-1152-5838-bdc6-82bd33fc2695
-- title:
--   Cost under $\beta^*$ equals the discounted Lindley functional asymptotically
-- statement:
--   Under the priority strategy $\beta^{*n}$, the discounted cost is asymptotically equal to the discounted Lindley functional, uniformly enough to pass to limits along any sequence of controls.
--
--   Let $a^n$ ($n\ge1$) be an arbitrary sequence of admissible controls of the adversary, and let $W^n_k$ be the Lindley chain of §7 driven by the job sizes of $a^n$:
--   $$W^n_0=0,\qquad W^n_k=\Big(W^n_{k-1}+n^{-1/2}\Big(\sum_{\ell}J^{\ell n}_k-1\Big)\Big)^+ .$$
--   Then for every $\eta>0$ and all sufficiently large $n$,
--   $$C^n(\beta^{*n}(a^n),a^n)\le \mathbb E\int_0^\infty e^{-t}W^n_{\lfloor nt\rfloor}\,dt+\eta
--   \quad\text{and}\quad
--   \mathbb E\int_0^\infty e^{-t}W^n_{\lfloor nt\rfloor}\,dt\le C^n(\beta^{*n}(a^n),a^n)+\eta .$$
--
--   This is the reduction used in §6–7 (around (53) and before (56)): by Lemmas 4 and 5, under $\beta^{*n}$ one has $h\cdot\hat Q^n-\hat W^{tot,n}\to0$, and by (57) the scaled total workload is within $2n^{-1/2}$ of $W^n_{\lfloor nt\rfloor}$. Together with the moment bound of Lemma 3, the cost and the Lindley functional therefore have the same limit points. It reduces the bounds (47) and (55) to statements about the Lindley chain alone.
--
--   **Formalization Note** The cost is the platform's lower Lebesgue integral `cost`, and the Lindley chain is `lindley n ω` evaluated on the job-size sequence $\omega$ distributed according to `(f n).law`.
-- source:
--   Atar, Castiel, Shadmi, arXiv:2204.05733v1, §6 p. 31 (the uniform-integrability step (53)) and §7 pp. 31-32 (reduction to (56) via Lemmas 4, 5 and (57))

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley

namespace HighUncertHT.Game

open MeasureTheory Filter

theorem cost_lindley {L : ℕ} (S : Setting L) (f : (n : ℕ) → AdversaryControl S n)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop,
      cost S n (betaStar S n) (f n) ≤
          ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-t) * lindley n ω ⌊(n : ℝ) * t⌋₊)) ∂(f n).law +
          ENNReal.ofReal η ∧
      ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-t) * lindley n ω ⌊(n : ℝ) * t⌋₊)) ∂(f n).law ≤
          cost S n (betaStar S n) (f n) + ENNReal.ofReal η := by sorry

end HighUncertHT.Game
