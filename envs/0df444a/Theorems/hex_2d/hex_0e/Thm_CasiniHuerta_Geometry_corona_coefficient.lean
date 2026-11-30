-- Prove2me | Theorems.hex_2d.hex_0e.Thm_CasiniHuerta_Geometry_corona_coefficient
-- name    : CasiniHuerta.Geometry.corona_coefficient
-- status  : Open
-- author  : @naimengye
-- created : 2026-11-25T18:33:00.020967+00:00
-- url     : https://prove2.me/theorems/2d0e8d39-de0f-47a2-8e7b-45bb553ade4f
-- title:
--   Eqs. (45)–(46) — the corona coefficient $k_E$ in odd and even dimensions (corrected: $((d-3)/2)!\to((D-3)/2)!$)
-- statement:
--   Conformal extensive theory with $C\equiv c$ in $D\ge3$ dimensions, $\gamma = C_D V(S^{D-2})V(S^{D-3})$. For $R>0$ and $L>0$ let $I(L)$ be the mutual information (13) between the ball of radius $R$ and the exterior of the concentric sphere of radius $R+L$ in $\mathbb R^{D-1}$, and $\mathcal A = V(S^{D-2})R^{D-2}$ the area of the inner sphere. Then the limit $k_E = \lim_{L\to0^+}L^{D-2}I(L)/\mathcal A$ in $I(A,B)\sim k\,\mathcal A/L^{D-2}$ (44) exists, and
--   $$k_E = (-1)^{D+1}\,2^{\frac{7-3D}2}\,\pi\,\frac{(D-4)!!}{\big(\frac{D-3}2\big)!}\,\frac{\gamma}{V(S^{D-2})}\quad(D\text{ odd}), \qquad (45)$$
--   $$k_E = \frac{\gamma\,(D/2-2)!}{2^{D/2-1}(D-3)!!\,V(S^{D-2})}\quad(D\text{ even}). \qquad (46)$$
--
--   Together with $s_E$ of (42), $k_E$ gives a ratio that distinguishes the extensive function from the holographic one, Eq. (48).
--
--   **Formalization Note** For $D = 3$, $(D-4)!! = (-1)!! = 1$; Lean's natural subtraction gives $(3-4)!! = 0!! = 1$, the same value.
--
--   Differences from the source:
--   - correction: (45) has ((d−3)/2)! with a lower-case d → ((D−3)/2)!; reason: notation typo: d is never defined. With D, (45) equals π C(D−3, (D−3)/2) γ / (2^{2D−5} V(S^{D−2})), the x → 1 limit of (40), for every odd D; checked numerically (30-digit quadrature of (39) at L = 10⁻⁵R) for D = 3, 5, 7, and (46) for D = 4, 6, 8. No case is excluded
--   - reading: I(A, B) ∼ k 𝒜 / L^{D−2} for the spherical corona with x = R₁/R₂ ∼ 1 → k_E = lim_{L→0⁺} L^{D−2} I / (V(S^{D−2}) R^{D−2}) for the ball of radius R and the exterior of radius R + L; reason: the leading term of I as the separation L → 0 defines k; 𝒜 is the area of the sphere
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 10 (PDF 10), Eqs. (44)–(46)

import Mathlib
import Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane
import Definitions.hex_f7.hex_4f.Def_CasiniHuerta_Geometry_Sphere

open Filter Topology Nat

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eqs. (44)–(46), p. 10 (PDF 10), with the typo `d → D` in (45) fixed.
Conformal extensive theory with `C = c` in `D ≥ 3` dimensions. For the spherical corona between
the ball of radius `R` and the exterior of the concentric sphere of radius `R + L`, the coefficient
`k_E = lim_{L→0⁺} L^{D-2} I(A, B) / 𝒜`, `𝒜 = V(S^{D-2}) R^{D-2}` the area (44), exists and equals
* for odd `D`: `k_E = (-1)^{D+1} 2^{(7-3D)/2} π (D-4)!! / ((D-3)/2)! · γ / V(S^{D-2})` (45);
* for even `D`: `k_E = γ (D/2 - 2)! / (2^{D/2-1} (D-3)!! V(S^{D-2}))` (46);
with `γ = C_D V(S^{D-2}) V(S^{D-3})`.

Formalization Note: at `D = 3` the paper's `(D-4)!! = (-1)!! = 1`; Lean's natural subtraction
gives `(3 - 4)‼ = 0‼ = 1`, the same value. -/
theorem corona_coefficient (D : ℕ) (hD : 3 ≤ D) (c R : ℝ) (hR : 0 < R) :
    (Odd D → Tendsto
      (fun L => L ^ (D - 2) * hyperplaneMI D (fun _ => c) (Metric.ball 0 R) {y | R + L < ‖y‖}
        / (sphereVolume (D - 2) * R ^ (D - 2)))
      (𝓝[>] 0)
      (𝓝 ((-1) ^ (D + 1) * (2 : ℝ) ^ (((7 : ℤ) - 3 * D) / 2) * Real.pi * ((D - 4)‼ : ℝ)
        / (((D - 3) / 2)! : ℝ) * (gammaConst D c / sphereVolume (D - 2))))) ∧
    (Even D → Tendsto
      (fun L => L ^ (D - 2) * hyperplaneMI D (fun _ => c) (Metric.ball 0 R) {y | R + L < ‖y‖}
        / (sphereVolume (D - 2) * R ^ (D - 2)))
      (𝓝[>] 0)
      (𝓝 (gammaConst D c * ((D / 2 - 2)! : ℝ)
        / (2 ^ (D / 2 - 1) * ((D - 3)‼ : ℝ) * sphereVolume (D - 2))))) := by sorry

end CasiniHuerta.Geometry
