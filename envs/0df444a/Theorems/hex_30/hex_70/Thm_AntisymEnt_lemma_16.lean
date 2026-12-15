-- Prove2me | Theorems.hex_30.hex_70.Thm_AntisymEnt_lemma_16
-- name    : AntisymEnt.lemma_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:13.655479+00:00
-- url     : https://prove2.me/theorems/3070f3c7-7e42-5aaf-a867-0f616497284f
-- title:
--   Lemma 16 — $t=(t_{[1111]},t_{[22]},t_{[211]})=(-1,\frac12,0)$; $\tilde\rho_{[1111]}=\alpha$, $\tilde\rho_{[22]}=\frac14\alpha+\frac34\sigma$, $\tilde\rho_{[211]}=\frac12\alpha+\frac12\sigma$
-- statement:
--   Let $\rho_y$ be the states (A5)-(A7), $\tilde\rho_y=\operatorname{Tr}_{BB'}\rho_y$ (an operator on $A\otimes A'\cong\mathbb C^d\otimes\mathbb C^d$) and $t_y=\operatorname{Tr}\tilde\rho_yF_{A:A'}$. Then
--   $$t=(t_{[1111]},t_{[22]},t_{[211]})=(-1,\tfrac12,0),$$
--   equivalently
--   $$\tilde\rho_{[1111]}=\alpha,\quad\tilde\rho_{[22]}=\tfrac14\alpha+\tfrac34\sigma,\quad\tilde\rho_{[211]}=\tfrac12\alpha+\tfrac12\sigma,$$
--   with $\alpha=\alpha_d$, $\sigma=\sigma_d$. The $[1111]$ statements are for $d\ge4$, the others for $d\ge3$.
--
--   Differences from the source:
--   - encoding: ρ_[1111] for unspecified d → d ≥ 4 for the [1111] clause, d ≥ 3 for the others; reason: ρ_[1111] = 24/(d(d−1)(d−2)(d−3)) P_[1111] is undefined at d = 3 (P_[1111] = 0); the appendix works with d ≥ 3 (Lemmas 14, 15)
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 16, p. 20

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 16** (arXiv:0910.4151v5, p. 20, (A8)-(A10)). With `ρ_y` the states (A5)-(A7),
`ρ̃_y = Tr_{BB'} ρ_y` and `t_y = Tr ρ̃_y F_{A:A'}`: `t = (−1, ½, 0)`; equivalently
`ρ̃_[1111] = α`, `ρ̃_[22] = ¼α + ¾σ`, `ρ̃_[211] = ½α + ½σ`. The `[1111]` clause is for `d ≥ 4`
(`ρ_[1111]` does not exist for `d = 3`); the others for `d ≥ 3`. -/
theorem lemma_16 :
    (∀ d : ℕ, 4 ≤ d →
      traceBBp (rhoY d .d1111) = alphaState d ∧
        (traceBBp (rhoY d .d1111) * swapOp d).trace = -1) ∧
    (∀ d : ℕ, 3 ≤ d →
      traceBBp (rhoY d .d22) = (1 / 4 : ℂ) • alphaState d + (3 / 4 : ℂ) • sigmaState d ∧
        (traceBBp (rhoY d .d22) * swapOp d).trace = 1 / 2) ∧
    (∀ d : ℕ, 3 ≤ d →
      traceBBp (rhoY d .d211) = (1 / 2 : ℂ) • alphaState d + (1 / 2 : ℂ) • sigmaState d ∧
        (traceBBp (rhoY d .d211) * swapOp d).trace = 0) := by sorry

end AntisymEnt
