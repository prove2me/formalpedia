-- Prove2me | Theorems.hex_24.hex_80.Thm_Werner2Copy_theorem_2_4
-- name    : Werner2Copy.theorem_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:20.068476+00:00
-- url     : https://prove2.me/theorems/24800e14-e1cd-5777-ab78-3383fde24f5e
-- title:
--   Theorem 2.4 — $\|\Pi_A^{(13)}\otimes\Pi_A^{(24)}\|_{S(2),12:34}=\tfrac12$: the bound $\langle\psi|Q|\psi\rangle\le\tfrac12$ for Schmidt rank $\le2$, attained
-- statement:
--   Let $d\ge2$ and $Q=\Pi_A^{(13)}\otimes\Pi_A^{(24)}$ on $(\mathbb C^d)^{\otimes2}_{12}\otimes(\mathbb C^d)^{\otimes2}_{34}$. For every unit vector $\psi$ with $\mathrm{SR}_{12:34}(\psi)\le2$,
--
--   $$
--   \langle\psi|Q|\psi\rangle\le\tfrac12,\tag{6}
--   $$
--
--   and the value $\tfrac12$ is attained by such a $\psi$; in other words $\|Q\|_{S(2),12:34}=\max\{\langle\psi|Q|\psi\rangle:\|\psi\|=1,\ \mathrm{SR}_{12:34}(\psi)\le2\}=\tfrac12$. In Lean: $\tfrac12$ is the greatest element of $\{\mathrm{Re}\langle\psi|Q|\psi\rangle:\|\psi\|=1,\ \mathrm{rank}\,M_\psi\le2\}$, $M_\psi$ the coefficient matrix across $12:34$.
--
--   Differences from the source:
--   - reading: "In other words, $\|Q\|_{S(2),12:34}=\tfrac12$" → `IsGreatest` of the set of values: the bound (6) and attainment of $\tfrac12$; reason: the paper's proof (p. 7) shows the bound is attained by $\psi_0=(|11\rangle|22\rangle+|22\rangle|11\rangle)/\sqrt2$ and writes the $S(2)$-norm as a max, $\|Q\|_{S(2)}=\max_{\|\psi\|=1,\mathrm{SR}\le2}\langle\psi|Q|\psi\rangle=\tfrac12$
--   - encoding: $\langle\psi|Q|\psi\rangle$, a real number → real part of `star ψ ⬝ᵥ Qproj ψ`; reason: $Q$ is an orthogonal projection, so the value is real
--   - encoding: bipartite pure state, $\mathrm{SR}(\psi)\le2$ → `normSq ψ = 1`, `(coeff1234 ψ).rank ≤ 2`; reason: unit norm; Schmidt rank across $12:34$ equals the rank of the coefficient matrix
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Theorem 2.4, p. 6

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-- **Theorem 2.4**, arXiv:2607.21367v3, p. 6. Let `d ≥ 2`. The value `½` is the greatest element of
`{⟨ψ|Q|ψ⟩ : ‖ψ‖ = 1, SR_{12:34}(ψ) ≤ 2}`, `Q = Π_A^(13) ⊗ Π_A^(24)`: every unit vector
`ψ ∈ (C^d)^{⊗2}_{12} ⊗ (C^d)^{⊗2}_{34}` of Schmidt rank at most two across `12:34` has
`⟨ψ|Q|ψ⟩ ≤ ½` (Eq. (6)), and the value `½` is attained, so `‖Q‖_{S(2),12:34} = ½`.
`⟨ψ|Q|ψ⟩` is real (`Q` is an orthogonal projection); its real part is compared. -/
theorem theorem_2_4 (d : ℕ) (hd : 2 ≤ d) :
    IsGreatest {r : ℝ | ∃ ψ : V4 d, WernerTwoCopy.vecNormSq ψ = 1 ∧ (coeff1234 ψ).rank ≤ 2 ∧
      r = (star ψ ⬝ᵥ Qproj ψ).re} (1 / 2) := by sorry

end Werner2Copy
