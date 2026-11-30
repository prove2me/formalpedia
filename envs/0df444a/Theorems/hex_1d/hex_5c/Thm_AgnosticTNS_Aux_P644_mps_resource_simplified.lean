-- Prove2me | Theorems.hex_1d.hex_5c.Thm_AgnosticTNS_Aux_P644_mps_resource_simplified
-- name    : AgnosticTNS.Aux.P644.mps_resource_simplified
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:19.502357+00:00
-- url     : https://prove2.me/theorems/1d5c7228-fc79-446a-8f7a-5e4982aa0d3f
-- title:
--   $\chi^c d^{\kappa_c+1}\le d^2\chi^{2c}$ and the path schedule bound (Eq. 6.44)
-- statement:
--   This is Eq. (6.44) in the proof of Theorem 6.16 (tomography using an MPS representation), together with the resulting bound on the path schedule.
--
--   Let $G$ be a graph on $[n]$ with $n\ge1$, let $d\ge2$ and $\chi\ge1$, and let $\pi$ be a linear ordering with cutwidth $c=\mathrm{cw}(\pi)$. Put $\kappa_c=\max\{1,\lceil\log_d(\chi^c)\rceil\}$. Then
--
--   $$
--   \chi^{c}d^{\kappa_c+1}\ \le\ d^2\chi^{2c},
--   $$
--
--   since $d^{\kappa_c}\le d\chi^c$. Moreover, the path schedule of $\pi$ (a learning sequence of length $n$) satisfies $r_i\,d^{a_i}\le d^2\chi^{2c}$ at every step. Choosing $\pi$ of optimal cutwidth turns the copy bound (6.40) into (6.41), $O\bigl(n^3\epsilon^{-4}(d^2\chi^{2\,\mathrm{cw}(G)}+\log(n/\delta))\bigr)$.
--
--   **Formalization Note** $\lceil\log_d(\chi^c)\rceil$ is `Nat.clog d (χ ^ cwOrd G π)`. The proof imports the platform theorem `AgnosticTNS.Aux.PTH.path_schedule_bounds` (Remark 5.13, Eqs. (5.31)–(5.32)).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Theorem 6.16, Eqs. (6.39)–(6.44), p.59

import Mathlib
import Theorems.hex_df.hex_1b.Thm_AgnosticTNS_Aux_PTH_path_schedule_bounds
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.P644

theorem mps_resource_simplified {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hn : 0 < n) (hχ : 1 ≤ χ)
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    χ ^ cwOrd G π * d ^ (max 1 (Nat.clog d (χ ^ cwOrd G π)) + 1) ≤ d ^ 2 * χ ^ (2 * cwOrd G π) ∧
    ∃ Ls : LearningSequence n, Ls.L = n ∧ ∀ i : Fin Ls.L,
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤ d ^ 2 * χ ^ (2 * cwOrd G π) := by sorry

end AgnosticTNS.Aux.P644
