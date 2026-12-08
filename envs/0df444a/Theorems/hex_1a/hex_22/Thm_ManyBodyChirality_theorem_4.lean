-- Prove2me | Theorems.hex_1a.hex_22.Thm_ManyBodyChirality_theorem_4
-- name    : ManyBodyChirality.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:46.178296+00:00
-- url     : https://prove2.me/theorems/1a226197-2dbb-52ae-9cc8-1f15d6cd27c7
-- title:
--   Theorem 4 — the Y-shaped tripartition is not three-partite chiral
-- statement:
--   Let $k$ be coprime to $d$ and let $\rho$ be the $\mathbb Z_d^{(k)}$ state of the Y-shaped patch at scale $n$ (three sectors meeting at the central tri-junction face $T_0$, Fig. 11). Then $\rho$ is not three-partite chiral: there are channels $Q_A,Q_B,Q_C$ with
--   $$(Q_A\otimes Q_B\otimes Q_C)(\rho)=\rho^* .$$
--   This holds at every scale and for every coprime $(d,k)$.
--
--   Differences from the source:
--   - reading: the Y-shaped partition of Fig. 11 → the hexagon $|x_1|,|x_2|,|x_1+x_2|<n+1$ around $T_0$ cut by the rays at $0^\circ,120^\circ,240^\circ$ from $T_0$ (lattice lines through face centres), every scale $n$; reason: the figure is schematic; all interfaces run through face centres and meet at $T_0$
--   - encoding: four-partite LO-chirality of Definition 3 (unitaries $U_{A_jR_j}$ with local ancillas, then a partial trace) → Definition 9: no product channel $\bigotimes_jQ_{A_j}$ (Kraus form) with $Q(\rho)=\rho^*$; reason: the two classes of maps coincide by Stinespring dilation; the paper switches to Definition 9 itself (p. 33)
--   - generalization: qudits of dimension $d\ge 2$ → every $d\ge1$; reason: $d=1$ is the trivial one-dimensional case; the statement specializes to the paper's for $d\ge2$
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, pp. 51–52, Theorem 4, Fig. 11

import Mathlib
import Definitions.hex_10.hex_47.Def_ManyBodyChirality_Patch

open Matrix

namespace ManyBodyChirality

/-- **Theorem 4** (arXiv:2606.20472v1, p. 51, Fig. 11). For coprime `d`, `k`, the `ℤ_d^{(k)}` mixed
state of the Y-shaped patch (three sectors meeting at the central tri-junction face `T₀`) is not
three-partite chiral at any scale: there are channels `Q_A`, `Q_B`, `Q_C` with
`(Q_A ⊗ Q_B ⊗ Q_C)(ρ) = ρ*`. -/
theorem theorem_4 (d : ℕ) [NeZero d] (k : ℤ) (hk : Int.gcd k d = 1) (n : ℕ) :
    ¬ NPartiteChiral (yPart n) (yState d k n) := by sorry

end ManyBodyChirality
