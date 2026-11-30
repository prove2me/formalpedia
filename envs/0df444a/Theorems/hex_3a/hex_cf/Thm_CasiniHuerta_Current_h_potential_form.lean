-- Prove2me | Theorems.hex_3a.hex_cf.Thm_CasiniHuerta_Current_h_potential_form
-- name    : CasiniHuerta.Current.h_potential_form
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:59.859434+00:00
-- url     : https://prove2.me/theorems/3acf59e5-390b-4584-84aa-972aa8b4d878
-- title:
--   Eq. (25) — with $C = (D-1)l^{2D-3}H'$, the bi-current is $J^{\mu\nu} = -\partial^\mu\partial^\nu H + g^{\mu\nu}\partial_\alpha\partial^\alpha H$
-- statement:
--   Let $D\ge2$, let $F, G$ be differentiable on $(0,\infty)$ and satisfy the conservation equation (16), and $C = G - F$.
--
--   1. There is a function $H$, differentiable on $(0,\infty)$, with
--   $$C(l) = (D-1)\,l^{2D-3}H'(l)\quad(l>0). \qquad (24)$$
--   2. For every such $H$, writing $h(s) = H(\sqrt{s\cdot s})$, the bi-current (15) satisfies at every space-like $s$ and for all $\mu,\nu$
--   $$J^{\mu\nu}(s) = -\partial^\mu\partial^\nu h(s) + g^{\mu\nu}\,\partial_\alpha\partial^\alpha h(s), \qquad (25)$$
--   where $\partial_\alpha = \partial/\partial s^\alpha$, $\partial^\mu = g^{\mu\alpha}\partial_\alpha$ and $\alpha$ is summed.
--
--   In this form the conservation of the current is manifest, and the flux (13) can be integrated to the boundary expression (27).
--
--   Differences from the source:
--   - encoding: J^{μν}(l) = −∂^μ∂^ν H(l) + g^{μν}∂_α∂^α H(l), F, G differentiated freely → derivatives of the function s ↦ H(√(s·s)) at space-like s, with F, G differentiable on (0, ∞); reason: H(l) in (25) is H composed with l = √(s·s); derivatives are otherwise undefined
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eqs. (24)–(25)

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction

namespace CasiniHuerta.Current

/-- arXiv:0812.1773v2, Eqs. (24)–(25), p. 5 (PDF 5). Let `D ≥ 2`, `F, G` differentiable on
`(0, ∞)` satisfying (16), and `C = G - F`.
1. There is a function `H`, differentiable on `(0, ∞)`, with `C(l) = (D-1) l^{2D-3} H'(l)` (24).
2. For every such `H`, writing `h(s) = H(√(s·s))`, the bi-current (15) is
   `J^{μν}(s) = -∂^μ ∂^ν h(s) + g^{μν} ∂_α ∂^α h(s)` (25) at every space-like `s`, where
   `∂_α = ∂/∂s^α` and `∂^μ = g^{μα} ∂_α`. -/
theorem h_potential_form (D : ℕ) (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (hode : ConservationODE D F G) :
    (∃ H : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) ∧ IsHFor D (cFunction F G) H) ∧
    (∀ H : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) → IsHFor D (cFunction F G) H →
      ∀ s : Fin D → ℝ, IsSpacelike s → ∀ μ ν : Fin D,
        biCurrent D F G s μ ν =
          -partialUp (fun s' => partialUp (fun s'' => H (lorentzLength s'')) ν s') μ s
            + metric μ ν *
              ∑ α, partialDeriv (fun s' => partialUp (fun s'' => H (lorentzLength s'')) α s') α s) := by sorry

end CasiniHuerta.Current
