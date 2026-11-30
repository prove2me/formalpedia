-- Prove2me | Theorems.hex_0d.hex_4c.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_piece_min
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.piece_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:21.075893+00:00
-- url     : https://prove2.me/theorems/0d4c79b9-ef82-446c-a311-843c096e179f
-- title:
--   Minimum of the five mesa pieces under perturbation
-- statement:
--   **Statement (minimum chain).** Let $V$ satisfy `PieceHyp` with $|\pi_k|\le\delta\le1/1000$. Suppose the centre value $y_c=V_{P+m+1}$ lies in $[0.3,0.7]$ and the four steep pieces are $V_{P+m+2}=T(y_r)$, $V_{P+m+3}=T(y_t)$, $V_{P+m+4}=T(y_l)$, $V_{P+m+5}=T(y_b)$ with $T=T_{[0,1]}$. Then the rescaling and minimum gates compute, after undoing the rescaling $u\mapsto\tfrac34u+\tfrac18$,
--   $$\tfrac43V_{P+m+18}-\tfrac16=\min\big(y_c+\mu_0,\;T(y_r)+\mu_1,\;T(y_t)+\mu_2,\;T(y_l)+\mu_3,\;T(y_b)+\mu_4\big).$$
--   Here $\mu=$ `muv π (P+m)` is an explicit linear combination of the perturbations of the rescaling and minimum gates. This is the minimum of the five affine pieces that defines a mesa in FGHS25 §4.1.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Lemma 5.1 (p.32), construction in Sections 5.1-5.3 (p.34-44). Sub-lemma of the formalized proof of Lemma 5.1 (own decomposition of the construction).

import Mathlib
import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_7d.hex_c9.Def_NetworkEquilibriumCLS_LinearNash_Quadratics

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem piece_min (n m : ℕ) (Γ : ℝ) (V : ℕ → ℝ) (P S0f S1f v0 v1 bd : ℕ) (abit : ℕ → ℕ)
    (π : ℕ → ℝ) (H : PieceHyp n m Γ V P S0f S1f v0 v1 bd abit π) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ)
    (hδ : δ ≤ 1 / 1000) (yc yr yt yl yb : ℝ) (hyc : 0.3 ≤ yc ∧ yc ≤ 0.7)
    (hc : V (P + m + 1) = yc) (hr : V (P + m + 2) = clip yr) (ht : V (P + m + 3) = clip yt)
    (hl : V (P + m + 4) = clip yl) (hb : V (P + m + 5) = clip yb) :
    4 / 3 * V (P + m + 18) - 1 / 6 = min (yc + muv π (P + m) 0) (min (clip yr + muv π (P + m) 1)
      (min (clip yt + muv π (P + m) 2) (min (clip yl + muv π (P + m) 3) (clip yb + muv π (P + m) 4)))) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
