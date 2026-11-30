-- Prove2me | Theorems.hex_41.hex_f0.Thm_ParityBarrier563_Trilinear_restrExpect_compose
-- name    : ParityBarrier563.Trilinear.restrExpect_compose
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:58:47.43353+00:00
-- url     : https://prove2.me/theorems/41f0e4f0-36d8-4de7-af0e-7e39ed3a96cb
-- title:
--   Composition of independent random restrictions
-- statement:
--   Let $V$ be a finite set of variables, $p_1,p_2\in\mathbb R$, and $G$ a real function of restrictions of $V$. Let $\varphi$ be a $p_1$-random restriction of $V$ and, given $\varphi$, let $\rho$ be an independent $p_2$-random restriction of $\mathrm{live}(\varphi)$; let $\varphi\rho$ be the composed restriction of $V$. Then
--
--   $$\mathbb E_\varphi\,\mathbb E_\rho\bigl[G(\varphi\rho)\bigr]=\mathbb E_{\sigma}\bigl[G(\sigma)\bigr],$$
--
--   where $\sigma$ is a $p_1p_2$-random restriction of $V$. That is, the composition of the two restrictions is a $p_1p_2$-random restriction.
--
--   This is used in the proof of Lemma 5.5 ("the composition $\varphi\rho$ ... is a $qp$-random restriction").
--
--   **Formalization Note** Expectations are the finite weighted sums `restrExpect`; the identity is polynomial in $p_1,p_2$.
-- source:
--   Chukhin, Li, Mihajlin, Zhong, Breaking the Parity Barrier for Constant-Depth Circuits, STOC 2027 submission #563, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/563.pdf, §5.1, proof of Lemma 5.5, p.18

import Mathlib
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction

set_option autoImplicit false

namespace ParityBarrier563.Trilinear

theorem restrExpect_compose (V : Type) [Fintype V] [DecidableEq V] (p₁ p₂ : ℝ)
    (G : Restriction V → ℝ) :
    restrExpect p₁ (fun φ : Restriction V =>
        restrExpect p₂ (fun ρ : Restriction (Live φ) => G (compose φ ρ))) =
      restrExpect (p₁ * p₂) G := by sorry

end ParityBarrier563.Trilinear
