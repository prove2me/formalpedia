-- Prove2me | Theorems.hex_14.hex_cb.Thm_SelfTestG5_lemma_B_3
-- name    : SelfTestG5.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:42.298232+00:00
-- url     : https://prove2.me/theorems/14cb0c88-a716-542d-bf39-cd1d477ebb5b
-- title:
--   Lemma B.3 (High parts of the conditional vectors) — $\|U_xV_yC_yQ_{r_x}\Omega-\frac{s_{xy}}2Q_0\Omega\|\le100\,000\,\delta$
-- statement:
--   In the setting of Lemma B.1, for $x=2,3$ and $y=1,2$,
--
--   $$\Big\|U_xV_yC_yQ_{r_x}\Omega-\frac{s_{xy}}2Q_0\Omega\Big\|\le\tau,\qquad\tau=100\,000\,\delta\quad\text{(B.32)},$$
--
--   with $U_x$, $r_x$, $V_y$ of (B.29), $C_y=B_{y2}+B_{y3}$ (B.30) and the signs $s_{21}=-1$, $s_{31}=-1$, $s_{22}=+1$, $s_{32}=-1$ (B.31).
--
--   Differences from the source:
--   - encoding: a projective strategy with a fixed normalized purification $\Omega$ → projective measurement families (Hermitian idempotent matrices summing to $I$) on arbitrary finite $H_A$, $H_B$ and a unit vector $\Omega\in(H_A\otimes H_B)\otimes H_E$; reason: every unit vector purifies its own reduced state, so this is the same family of instances
--   - generalization: $\delta=\sqrt{12\varepsilon}$ for the strategy's $\varepsilon\in[0,1]$ with the loss bound (B.1) → any real $\delta\ge0$ with $\sum_{w=0}\|A_{xa}B_{yb}\Omega\|^2\le\delta^2$; reason: taking $\delta=\sqrt{12\varepsilon}$ gives the paper's statement; the proof uses only (B.1), as the Appendix B preamble says
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Lemma B.3, p. 21

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma B.3 (High parts of the conditional vectors)** (arXiv:2609.24349v1, p. 21). In the
setting of Lemma B.1 (projective strategy, normalized `Ω`, `δ ≥ 0` with (B.1)), for `x = 2, 3` and
`y = 1, 2`: `‖U_x V_y C_y Q_{r_x} Ω − (s_xy/2) Q_0 Ω‖ ≤ τ`, `τ = 100 000 δ` (B.32), with `U_x`,
`r_x`, `V_y` of (B.29), `C_y = B_{y2} + B_{y3}` (B.30) and the signs `s_xy` of (B.31). -/
theorem lemma_B_3 {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hloss : lossSum A B Ω ≤ δ ^ 2) :
    ∀ x : Fin 4, (x = 2 ∨ x = 3) → ∀ y : Fin 3, (y = 1 ∨ y = 2) →
      vnorm ((aliceOp (Ux A x) * bobOp (Vy B y * Cy B y * labelQ B (rx x))) *ᵥ Ω -
          (((sxy x y / 2 : ℝ)) : ℂ) • (bobOp (labelQ B 0) *ᵥ Ω)) ≤ 100000 * δ := by sorry

end SelfTestG5
