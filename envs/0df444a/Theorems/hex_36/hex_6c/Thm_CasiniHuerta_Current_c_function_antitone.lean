-- Prove2me | Theorems.hex_36.hex_6c.Thm_CasiniHuerta_Current_c_function_antitone
-- name    : CasiniHuerta.Current.c_function_antitone
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:38.810389+00:00
-- url     : https://prove2.me/theorems/366c2651-ea6b-53f5-9af6-04278b2340bf
-- title:
--   Eq. (20) — C-theorem: $C = G - F$ is decreasing for a conserved, light-cone-positive bi-current
-- statement:
--   Let $D\ge2$ be the space-time dimension and let $F, G$ be real functions, differentiable on $(0,\infty)$. Let $J^{\mu\nu}(s) = s^\mu s^\nu G(l)/l^{2D} - g^{\mu\nu}F(l)/l^{2(D-1)}$, $l = \sqrt{s\cdot s}$, be the bi-current (15) on space-like separations $s$ of Minkowski space $\mathbb R^{1,D-1}$ (signature $-,+,\dots,+$). Assume that
--
--   1. $J$ is conserved: $\partial_\mu J^{\mu\nu}(s) = 0$ for every space-like $s$ and every $\nu$ (14);
--   2. $J$ is positive on the light cone: $\eta_{1\mu}J^{\mu\nu}(s)\eta_{2\nu}\ge0$ for every space-like $s$ and all $\eta_1,\eta_2$ in the closed future light cone (17).
--
--   Then the dimensionless function $C(l) = G(l) - F(l)$ (19) is decreasing:
--   $$C'(l)\le 0\quad\text{for every } l>0, \qquad (20)$$
--   and $C$ is non-increasing on $(0,\infty)$.
--
--   This is the paper's connection between extensivity and renormalization-group irreversibility: for extensive theories in any dimension, $C$ behaves like Zamolodchikov's $c$-function, and at a conformal point it equals the constant $C(0)$ that fixes all the universal coefficients of Section 4.
--
--   **Formalization Note** The hypotheses are on the bi-current itself, (14) and (17), not on their consequences (16) and (18).
--
--   Differences from the source:
--   - reading: theories with extensive mutual information, whose bi-current takes the form (15) → F, G arbitrary; hypotheses (14) and (17) imposed directly on the bi-current (15); reason: the passage from extensivity to (13)–(15) is the paper's physical derivation; (20) is derived from (14), (15) and (17), which the statement assumes
--   - encoding: F, G differentiated freely; 'in any dimensions' → F, G differentiable at every l > 0; D ≥ 2; reason: derivatives are otherwise undefined; for D ≤ 1 there are no space-like vectors and the hypotheses are empty
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eqs. (19)–(20), from (14) p. 4, (15) p. 4, (16) p. 4, (17) p. 5

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction

namespace CasiniHuerta.Current

/-- arXiv:0812.1773v2, Eqs. (19)–(20), p. 5 (PDF 5): the C-theorem for an extensive mutual
information. Let `D ≥ 2` and `F, G` differentiable on `(0, ∞)`, and let `J` be the bi-current (15).
If `J` is conserved (14) at every space-like separation and positive on the future light cone
(17), then `C(l) = G(l) - F(l)` is decreasing: `C'(l) ≤ 0` for every `l > 0` (20), and `C` is
antitone on `(0, ∞)`. -/
theorem c_function_antitone (D : ℕ) [NeZero D] (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (hcons : IsConserved D F G) (hpos : IsLightConePositive D F G) :
    (∀ l : ℝ, 0 < l → deriv (cFunction F G) l ≤ 0) ∧ AntitoneOn (cFunction F G) (Set.Ioi 0) := by sorry

end CasiniHuerta.Current
