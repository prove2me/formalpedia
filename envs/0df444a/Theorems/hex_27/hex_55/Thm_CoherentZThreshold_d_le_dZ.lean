-- Prove2me | Theorems.hex_27.hex_55.Thm_CoherentZThreshold_d_le_dZ
-- name    : CoherentZThreshold.d_le_dZ
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:15.929525+00:00
-- url     : https://prove2.me/theorems/27554c2f-bc06-569a-9b7d-ec50c7ae7658
-- title:
--   $d\le d_Z$ (Sec. II B, after Eq. (16)): the code distance is at most the minimum logical-Z weight
-- statement:
--   For every CSS code with $k\ge1$ logical qubits, the code distance $d$ (the minimum weight of a nontrivial logical Pauli operator, i.e. of a Pauli in $\mathcal N(\mathcal S)\setminus(\mathcal S\cdot\mathcal Z)$) satisfies $d\le d_Z$, where $d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\ne0\}$.
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the code distance $d=\min\{|L|:L\in\mathcal N(\mathcal S)\setminus(\mathcal S\cdot\mathcal Z)\}$ → `CSSCode.distance`: minimum of `pauliWt x z` over symplectic pairs $(x|z)$ with $H_Zx^\top=0$, $H_Xz^\top=0$, not both in the row spaces of $H_X$, $H_Z$; reason: Paulis up to phase are symplectic pairs; commuting with all generators is membership in $\mathcal N(\mathcal S)$; same minimum
--   - reading: $d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\neq0\}$ (16), a minimum over a set nonempty only when $k\ge1$ → `CSSCode.dZ` (`sInf` in ℕ) with the hypothesis $1\le k$; reason: $d_Z$ is defined only for $k\ge1$; every code to which the paper applies the statement has $k\ge1$
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, d ≤ d_Z (Sec. II B, after Eq. (16)), p. 4

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **`d ≤ d_Z`** (Sec. II B, after Eq. (16), p. 4). For a CSS code with `k ≥ 1`, the code distance
`d` (minimum weight of a Pauli operator in `N(S) \ (S·Z)`) is at most `d_Z`, the minimum weight of a
nontrivial logical Z operator. -/
theorem d_le_dZ {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (hk : 1 ≤ k) :
    C.distance ≤ C.dZ := by sorry

end CoherentZThreshold
