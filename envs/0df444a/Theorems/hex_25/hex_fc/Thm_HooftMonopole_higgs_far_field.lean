-- Prove2me | Theorems.hex_25.hex_fc.Thm_HooftMonopole_higgs_far_field
-- name    : HooftMonopole.higgs_far_field
-- status  : Proved
-- author  : @steinfurt
-- created : 2026-12-11T15:18:21.571692+00:00
-- url     : https://prove2.me/theorems/25fc7337-c984-5487-b1b5-92a8c2f04e82
-- title:
--   The Higgs field of a radial monopole tends to the radial isovector $Fx/|x|$
-- statement:
--   Let $(q,w)$ be a radial monopole for coupling $e$, self-coupling $\lambda$ and vacuum value $F$: the hedgehog fields $Q_a(x)=x_aq(|x|)$, $W^a_{\ i}(x)=\varepsilon_{iab}x_bw(|x|)$ are smooth of finite energy, $(q,w)$ is critical for the reduced radial energy, and at infinity
--   $$
--   q(r)=\frac{F}{r}+O(e^{-\kappa r}),\qquad q'(r)=-\frac{F}{r^2}+O(e^{-\kappa r})
--   $$
--   for some $\kappa>0$ together with the analogous bounds on $w$ and $w'$.
--
--   Then the Higgs field has the monopole boundary condition
--   $$
--   Q_a(x)-F\,\frac{x_a}{|x|}\longrightarrow 0\qquad(|x|\to\infty),
--   $$
--   i.e. $\mathrm{hedgehogHiggs}(q)(x)-(F/|x|)\,x\to 0$ as $|x|\to\infty$.
--
--   This is the first half of 't Hooft's far-field statement (2.6)/(2.11), and the concrete content of the boundary condition that forces the Higgs field to possess a zero: asymptotically the isovector points radially with fixed length $F$. The exponentially small correction to the power law $F/r$ makes the convergence quantitative; the proof is a direct norm estimate
--   $$
--   \left|\left(q(|x|)-\frac{F}{|x|}\right)x\right|=\left|q(|x|)-\frac{F}{|x|}\right||x|\le C\,|x|\,e^{-\kappa|x|}\longrightarrow 0 .
--   $$
--
--   **Formalization Note** The convergence is with respect to the cocompact filter on $\mathbb R^3$; the exponential decay hypothesis is part of the predicate `IsRadialMonopole` of `HooftMonopole_Radial`.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 p. 279, eqs. (2.6), (2.11)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem higgs_far_field (e lam F : ℝ) (q w : ℝ → ℝ) (h : IsRadialMonopole e lam F q w) :
    Tendsto (fun x : Space => hedgehogHiggs q x - (F / ‖x‖) • x) (cocompact Space) (𝓝 0) := by sorry

end HooftMonopole
