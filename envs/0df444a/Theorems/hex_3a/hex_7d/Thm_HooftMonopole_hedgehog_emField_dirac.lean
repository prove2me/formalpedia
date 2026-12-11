-- Prove2me | Theorems.hex_3a.hex_7d.Thm_HooftMonopole_hedgehog_emField_dirac
-- name    : HooftMonopole.hedgehog_emField_dirac
-- status  : Proved
-- author  : @steinfurt
-- created : 2026-12-11T16:02:00.7711+00:00
-- url     : https://prove2.me/theorems/3a7dfa5f-1e1e-5184-9772-ad9769114284
-- title:
--   The gauge-invariant field of a hedgehog configuration is exactly the Dirac monopole field
-- statement:
--   Let $e>0$, let $q,w:\mathbb R\to\mathbb R$ be radial profiles whose hedgehog fields
--   $$
--   Q_a(x)=x_a\,q(|x|),\qquad W^a_{\ i}(x)=\varepsilon_{iab}\,x_b\,w(|x|)
--   $$
--   are $C^\infty$ on $\mathbb R^3$, let $x\ne0$ with $q(|x|)>0$, and let $F_{ij}$ be 't Hooft's gauge-invariant electromagnetic tensor (2.17),
--   $$
--   F_{ij}=\frac{1}{|Q|}\,Q_aG^a_{ij}-\frac{1}{e|Q|^3}\,\varepsilon_{abc}\,Q_a\,(D_iQ_b)(D_jQ_c).
--   $$
--   Then $F_{ij}$ is exactly the Dirac monopole field
--   $$
--   F_{ij}(x)=-\frac{1}{e\,|x|^3}\sum_{a}\varepsilon_{ija}\,x_a .
--   $$
--
--   The identity is independent of the profiles: every smooth unit-radial hedgehog configuration, not only a solution of the field equations, carries the same gauge-invariant field. This is why the electromagnetic charge of the ansatz is fixed by the boundary condition rather than by a singularity, and it reduces the asymptotic statement (2.20) to the elementary observation that the profile is eventually positive.
--
--   The smoothness hypothesis is essential: the tensor is built from Fréchet derivatives of the fields, so without differentiability of $q$ and $w$ at $|x|$ the left-hand side degenerates to zero (Lean's $\mathrm{fderiv}$ of a non-differentiable map is $0$).
--
--   **Formalization Note** `emField`, `higgsNormSq`, `hedgehogHiggs`, `hedgehogGauge`, `levi` are the definitions of `HooftMonopole_Defs`. Smoothness of the hedgehog fields is the form in which a radial monopole provides the differentiability of the profiles; it can be weakened to `DifferentiableAt ℝ q ‖x‖` and `DifferentiableAt ℝ w ‖x‖`.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 p. 281, eqs. (2.8), (2.17), (2.20)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real

namespace HooftMonopole

theorem hedgehog_emField_dirac (e : ℝ) (he : 0 < e) (q w : ℝ → ℝ) (x : Space) (hx : x ≠ 0)
    (hQ : ContDiff ℝ (⊤ : ℕ∞) (hedgehogHiggs q))
    (hW : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (hedgehogGauge w i))
    (hq : 0 < q ‖x‖) (i j : Fin 3) :
    emField e (hedgehogHiggs q) (hedgehogGauge w) i j x =
      -(1 / (e * ‖x‖ ^ 3)) * ∑ a, levi i j a * x a := by sorry

end HooftMonopole
