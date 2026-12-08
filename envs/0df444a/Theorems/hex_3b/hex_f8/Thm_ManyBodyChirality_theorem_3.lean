-- Prove2me | Theorems.hex_3b.hex_f8.Thm_ManyBodyChirality_theorem_3
-- name    : ManyBodyChirality.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:14.200969+00:00
-- url     : https://prove2.me/theorems/3bf8b40d-3b5f-5f33-a9fd-0b3cde285489
-- title:
--   Theorem 3 — four-partite chirality of $\rho_{ABCD}$
-- statement:
--   Let $k$ be coprime to $d$ and let $\rho_{ABCD}$ be the $\mathbb Z_d^{(k)}$ state of the Fig. 6 patch at scale $n\ge1$, partitioned into $A,B,C,D$. Then $\rho_{ABCD}$ is four-partite chiral (no product channel $Q_A\otimes Q_B\otimes Q_C\otimes Q_D$ maps it to $\rho_{ABCD}^*$) if and only if $\mathcal A_d^{(k)}\not\simeq\mathcal A_d^{(-k)}$.
--
--   The obstruction to complex conjugation is thus visible to four-partite, but (Theorem 4) not to three-partite, product operations.
--
--   Differences from the source:
--   - reading: the partition of Fig. 6 ($ABCD$ an open disk, $D$ central, all pairs adjacent, $E$ the surrounding region) → the pinwheel partition at every scale $n\ge1$: hexagon $|x_1|,|x_2|,|x_1+x_2|<3n+1$; $D$ the triangle $x_1>-n,x_2>-n,x_1+x_2<n$; $A,B,C$ cut off by the rays continuing its sides; reason: the figure is schematic; every interface runs through face centres along lattice lines, as in eqs. (134)–(136), and each pair of parts shares an edge; at $n=0$ the central part $D$ is empty, so that member of the pattern is not a four-part partition of the figure's shape
--   - encoding: four-partite LO-chirality of Definition 3 (unitaries $U_{A_jR_j}$ with local ancillas, then a partial trace) → Definition 9: no product channel $\bigotimes_jQ_{A_j}$ (Kraus form) with $Q(\rho)=\rho^*$; reason: the two classes of maps coincide by Stinespring dilation; the paper switches to Definition 9 itself (p. 33)
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 34, Theorem 3

import Mathlib
import Definitions.hex_10.hex_47.Def_ManyBodyChirality_Patch

open Matrix

namespace ManyBodyChirality

/-- **Theorem 3 (Four-partite chiral)** (arXiv:2606.20472v1, p. 34). For coprime `d`, `k` and the
Fig. 6 partition `ABCD` at every scale `n ≥ 1` (at `n = 0` the central part `D` is empty, so the
pattern is not a four-part partition): `ρ_ABCD` is four-partite (LO-)chiral if and only if
`A_d^{(k)} ≄ A_d^{(-k)}`. -/
theorem theorem_3 (d : ℕ) [NeZero d] (k : ℤ) (hk : Int.gcd k d = 1) (n : ℕ) (hn : 1 ≤ n) :
    NPartiteChiral (fig6Part n) (fig6State d k n) ↔ ¬ (Zkd d k).Iso (Zkd d (-k)) := by sorry

end ManyBodyChirality
