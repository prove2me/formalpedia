-- Prove2me | Theorems.hex_2f.hex_06.Thm_HooftMonopole_radial_energy_integrable
-- name    : HooftMonopole.radial_energy_integrable
-- status  : Proved
-- author  : @steinfurt
-- created : 2026-12-11T20:03:56.834204+00:00
-- url     : https://prove2.me/theorems/2f06bf9e-3f44-54d2-98d8-fa21ffe385e7
-- title:
--   The energy density of a radial monopole is integrable on $\mathbb R^3$
-- statement:
--   Let $e,\lambda,F$ be the couplings and let $(q,w)$ be a radial monopole: the hedgehog fields $Q_a(x)=x_aq(|x|)$, $W^a_{\ i}(x)=\varepsilon_{iab}x_bw(|x|)$ are $C^\infty$ and the radial energy density $r\mapsto r^2\mathcal E_{\mathrm{rad}}(r)$ is integrable on $(0,\infty)$. Then the three-dimensional energy density
--   $$
--   \mathcal E=\tfrac14G^a_{ij}G^a_{ij}+\tfrac12D_iQ_aD_iQ_a+\tfrac18\lambda\,(Q_aQ_a-F^2)^2
--   $$
--   is integrable on $\mathbb R^3$.
--
--   This is the finiteness of the monopole's energy as a genuine Lebesgue integral. It rests on two facts: at every $x\ne0$ the density equals the radial integrand at $r=|x|$ (eq. (2.9)), and spherical coordinates convert the three-dimensional integral into
--   $$
--   \int_{\mathbb R^3}f(|x|)\,dx=4\pi\int_0^\infty r^2f(r)\,dr,
--   $$
--   so integrability on $\mathbb R^3$ is exactly integrability of $r\mapsto r^2\mathcal E_{\mathrm{rad}}(r)$ on $(0,\infty)$.
--
--   **Formalization Note** The equality of $\mathcal E$ with the radial integrand is the milestone `HooftMonopole.hedgehog_energyDensity`; the spherical-coordinates formula is Mathlib's `MeasureTheory.integrable_fun_norm_addHaar` (in dimension $3$ it reads `Integrable (f‖·‖) ↔ IntegrableOn (y^2 • f y) (Ioi 0)`).
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 pp. 279-280, eq. (2.9)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem radial_energy_integrable (e lam F : ℝ) (q w : ℝ → ℝ)
    (h : IsRadialMonopole e lam F q w) :
    Integrable (energyDensity e lam F (hedgehogHiggs q) (hedgehogGauge w)) := by sorry

end HooftMonopole
