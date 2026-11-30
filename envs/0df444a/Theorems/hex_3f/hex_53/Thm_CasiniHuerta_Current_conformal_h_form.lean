-- Prove2me | Theorems.hex_3f.hex_53.Thm_CasiniHuerta_Current_conformal_h_form
-- name    : CasiniHuerta.Current.conformal_h_form
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:31:28.25387+00:00
-- url     : https://prove2.me/theorems/3f537ce5-2b18-4331-8199-a6b0862e27fb
-- title:
--   Eq. (28) — conformal case: $H(l) = -C_D/l^{2D-4}$ with $C_D = C(0)/(2(D-1)(D-2))$
-- statement:
--   Let $D\ge3$ and suppose $C$ is constant, $C\equiv c = C(0)$ (a conformal theory). Let $C_D = \dfrac{C(0)}{2(D-1)(D-2)}$. Then:
--
--   1. every $H$, differentiable on $(0,\infty)$, with $c = (D-1)l^{2D-3}H'(l)$ for all $l>0$ (24) has the form
--   $$H(l) = -\frac{C_D}{l^{2D-4}} + k\qquad(l>0) \qquad (28)$$
--   for some constant $k$;
--   2. $H(l) = -C_D/l^{2D-4}$ itself satisfies (24) with $C\equiv c$.
--
--   The constant $k$ never matters, since it drops out of (27); the conformal potential (28) is the input of every computation of Section 4.
--
--   Differences from the source:
--   - reading: H(l) = −C_D / l^{2D−4} → every solution of (24) is −C_D / l^{2D−4} plus a constant, and −C_D / l^{2D−4} is a solution; reason: (24) determines H only up to an additive constant, which the paper calls arbitrary (p. 5)
--   - encoding: the conformal case, any dimension where C_D is defined → D ≥ 3; reason: C_D has D − 2 in its denominator; at D = 2 Lean's division by zero would give C_D = 0
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eq. (28) and the following sentence

import Mathlib
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction

namespace CasiniHuerta.Current

/-- arXiv:0812.1773v2, Eq. (28), p. 5 (PDF 5). In a conformal theory `C` is constant, `C = C(0) = c`,
and for `D ≥ 3` the potential `H` of (24) has the form `H(l) = -C_D / l^{2D-4}` with
`C_D = C(0) / (2(D-1)(D-2))`:
1. every `H` differentiable on `(0, ∞)` with `c = (D-1) l^{2D-3} H'(l)` for all `l > 0` equals
   `-C_D / l^{2D-4}` plus an additive constant on `(0, ∞)`;
2. `H(l) = -C_D / l^{2D-4}` itself satisfies (24) with `C = c`. -/
theorem conformal_h_form (D : ℕ) (hD : 3 ≤ D) (c : ℝ) :
    (∀ H : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) → IsHFor D (fun _ => c) H →
      ∃ k : ℝ, ∀ l : ℝ, 0 < l → H l = -conformalConst D c / l ^ (2 * D - 4) + k) ∧
    IsHFor D (fun _ => c) (fun l => -conformalConst D c / l ^ (2 * D - 4)) := by sorry

end CasiniHuerta.Current
