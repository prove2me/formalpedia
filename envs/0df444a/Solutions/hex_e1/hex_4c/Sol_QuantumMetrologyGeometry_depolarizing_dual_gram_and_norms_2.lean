-- Prove2me | solution 2 for QuantumMetrologyGeometry.depolarizing_dual_gram_and_norms
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:32:08.446258+00:00
-- url     : https://prove2.me/submissions/021a1355-867a-485e-984a-95905edca269

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (k l s b nk nl : Int) :
    let d := k + l
    let A := b - s + d * k * s
    let B := b - s + d * l * s
    -- (1) ||w_k||^2 = c_p^2 + c_m^2 l^2 = A / (d k) (cleared by d^2 k b)
    (d * d * s + (b - s)) * k + (b - s) * l = d * A ∧
    -- (2) ||w_l||^2 = c_p^2 + c_m^2 k^2 = B / (d l) (cleared by d^2 l b)
    (d * d * s + (b - s)) * l + (b - s) * k = d * B ∧
    -- (3) Exact Gram-matrix dual symmetry (G M_W)_{12} = (G M_W)_{21} (cleared by 2*(nk + nl))
    2 * s * nk - s * (nk + nl) = s * (nk + nl) - 2 * s * nl := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩
