-- Prove2me | Theorems.hex_2d.hex_85.Thm_ChainMapHierarchy_main_result_3d_toric_ccz
-- name    : ChainMapHierarchy.main_result_3d_toric_ccz
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:23.497487+00:00
-- url     : https://prove2.me/theorems/2d8595bb-f086-5e31-8197-a42fda91b836
-- title:
--   Main result: addressable CCZ gates in the 3D toric code — any triple of logical qubits in any number of copies
-- statement:
--   For every number $N\ge1$ of copies of the 3D toric code $3TC=I_x\otimes I_y\otimes I^z$ there is a depth $D$ with the following property. The logical qubits are $(b,x)$, $(b,y)$, $(b,z)$, labeled by the direction of their $\bar Z$. For every distance $d\ge2$ and every triple of distinct logical qubits, the logical $\overline{CCZ}$ on exactly that triple is implemented by a circuit of multi-controlled $Z$ gates on at most three qubits, of depth at most $D$. These gates are physical $CCZ$ gates together with the lower-level $CZ$ and $Z$ corrections of Section IV C 2. The triples include the three qubits of a single copy, which gives the intra-block $\overline{CCZ}_{xyz}$.
--
--   Differences from the source:
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - reading: "addressable CCZ gates" in constant depth along the family → one depth bound $D$ for all distances $d\ge2$ and all triples; reason: constant depth in the distance; for each fixed $d$ a finite-depth circuit of $Z$, $CZ$, $CCZ$ gates exists (the phase $(\bar Z_1\cdot y)(\bar Z_2\cdot y)(\bar Z_3\cdot y)$ is a cubic polynomial), so $d\ge2$ is equivalent to "for all sufficiently large $d$"
--   - reading: physical gates "CCZ gates" → multi-controlled $Z$ gates on at most three qubits ($CCZ$, $CZ$, $Z$); reason: the intra-block construction (p. 42) holds "up to corrections by $CZ$ and $\bar Z$ operators"
--   - encoding: logical qubits labeled by the direction of $\bar Z$ → logical $\bar X$ representatives $L^x=l^1_x\otimes l^0_y\otimes l_{z1}$, $L^y=l^0_x\otimes l^1_y\otimes l_{z1}$, $L^z=l^0_x\otimes l^0_y\otimes l_{z0}$; reason: the dual basis of the $\bar Z$ basis $L_x,L_y,L_z$ of Eqs. (176), (181)
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, abstract and Section I A, p. 3; Section IV C, pp. 40-42

import Mathlib
import Definitions.hex_62.hex_ec.Def_ChainMapHierarchy_ToricCodes

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Main result: addressable CCZ gates in the 3D toric code** (Section IV C),
arXiv:2609.02999v1, p. 3.

For every number `N ≥ 1` of copies of the 3D toric code `3TC = I_x ⊗ I_y ⊗ I^z` (logical qubits
`(b, x)`, `(b, y)`, `(b, z)` labeled by the direction of their `Z̄`) there is a depth `D` such that
for every distance `d ≥ 2` and every triple of distinct logical qubits — including the three qubits
of a single copy (intra-block `CCZ̄_{xyz}`) — the logical `CCZ̄` on exactly that triple is
implemented by a circuit of multi-controlled `Z` gates on at most three qubits (`CCZ`, with the
lower-level `CZ` and `Z` corrections of Section IV C 2) of depth `≤ D`. -/
theorem main_result_3d_toric_ccz (N : ℕ) (hN : 1 ≤ N) :
    ∃ D : ℕ, ∀ d ≥ 2, ∀ q₁ q₂ q₃ : Fin N × Fin 3, q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      ∃ U : Op (Fin N × (tc3 d).Qubit), HasDepthAtMost (IsMCZGateUpTo 3) D U ∧
        Implements (blockLogState (tc3 d) (tc3Xrep d) N) U (mczOp {q₁, q₂, q₃}) := by sorry

end ChainMapHierarchy
