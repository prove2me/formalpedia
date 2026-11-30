-- Prove2me | Theorems.hex_21.hex_c2.Thm_BrickworkPorterThomas_Convergence_F6_projector_lower_tail_order
-- name    : BrickworkPorterThomas.Convergence.F6_projector_lower_tail_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:05:06.75357+00:00
-- url     : https://prove2.me/theorems/21c27b4f-57d5-493e-ad50-aff00013c7bb
-- title:
--   Lower tail of marginal masses from a moment of order j
-- statement:
--   This is the anticoncentration estimate of Eq. (128) of the source, with the moment order decoupled from the design order.
--
--   Let $U=G_*C\sim\mathcal C(l+1)$ be a depth-$(l+1)$ brickwork circuit on $n=2M$ qubits, $d=2^n$, and suppose $\mathcal C(l+1)$ is an additive $d^{-k}$-approximate unitary $k$-design. Let $G_*$ be the gate at position $p$ of the final layer, $S=S_i$ the $i$-th enlarged ring interval around its output pair, $x$ a fixed string, $r=2^{|S|}$, and
--
--   $$R_S=\sum_{z\in\{0,1\}^S}|\langle z,x_{\bar S}|C|0^n\rangle|^2 .$$
--
--   Then for every even $j$ with $2\le j\le k$,
--
--   $$\Pr\Big[R_S<\frac{r}{2d}\Big]\le\frac{2^j\,j!}{r^{j/2}} .$$
--
--   The source uses this with the fixed order $j=8$ (Eq. (128)) for designs of arbitrary order $k\ge 8$; it follows from Markov's inequality applied to the $j$-th centered moment of $R_S$, which the design matches with the Haar value up to $2^jd^{-k}$, together with the Haar bound of Eq. (137).
-- source:
--   Eqs. (128)-(138), pp. 19-20

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem F6_projector_lower_tail_order (M l k j : ℕ) (p i : Fin M)
    (x : Bits (2 * M)) (hM : 1 ≤ M) (hj : 2 ≤ j) (hjeven : Even j) (hjk : j ≤ k)
    (hdesign : IsApproxDesign (circuitLaw M (l + 1)) k (designTol M k)) :
    let S := expandedInterval M l p i
    gateLaw M (l + 1)
        {g | marginalMass p S x g < (2 : ℝ) ^ S.card / (2 * (2 : ℝ) ^ (2 * M))} ≤
      ENNReal.ofReal ((2 : ℝ) ^ j * j.factorial / ((2 : ℝ) ^ S.card) ^ (j / 2)) := by sorry

end BrickworkPorterThomas.Convergence
