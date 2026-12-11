-- Prove2me | Theorems.hex_29.hex_8a.Thm_Suzuki2026_nm2_compressed_square
-- name    : Suzuki2026.nm2_compressed_square
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:02:45.942849+00:00
-- url     : https://prove2.me/theorems/298af956-2f17-5afd-a118-4486e9660dab
-- title:
--   $(n,n-2)$ compressed square $(P_\theta D_iP_\theta)^2=(1-2/n)P_\theta$
-- statement:
--   For $n\ge1$, angles with $\sum_ie^{2i\theta_i}=0$ and every $i$: $(P_\theta D_iP_\theta)^2=(1-2/n)P_\theta$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Appendix (readout statistics of the $(n,n-2)$ strategies)

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem nm2_compressed_square {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : AngleCond θ) (i : Fin n) :
    (Ptheta θ * D i * Ptheta θ) * (Ptheta θ * D i * Ptheta θ) = (1 - 2 / (n : ℂ)) • Ptheta θ := by sorry

end Suzuki2026
