-- Prove2me | Theorems.hex_00.hex_bd.Thm_ChainMapHierarchy_main_result_2d_toric_clifford
-- name    : ChainMapHierarchy.main_result_2d_toric_clifford
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:12.290463+00:00
-- url     : https://prove2.me/theorems/00bde60f-09e0-556f-824e-a0b0f32b4c65
-- title:
--   Main result: full Clifford group in the 2D toric code — transversal $\bar S$, $\overline{CZ}$, $\overline{CNOT}$ and addressable $\bar H$ on $N$ blocks
-- statement:
--   For every number $N\ge1$ of 2D toric code blocks there is a depth $D$ such that the following holds for every distance $d\ge2$. The logical qubits are $(b,x)$ and $(b,y)$, labeled by their $\bar Z$ logicals (Eq. (143)).
--   * $\bar S$ on any logical qubit is implemented exactly by a circuit of $CZ$, $S$, $S^\dagger$ gates of depth at most $D$.
--   * $\overline{CZ}$ on any pair of distinct logical qubits, in the same or in different blocks, is implemented by a circuit of $CZ$ gates with single-qubit $Z$ corrections, of depth at most $D$.
--   * $\overline{CNOT}$ on any ordered pair of distinct logical qubits is implemented by a circuit of $\mathrm{CNOT}$ gates of depth at most $D$.
--   * The addressable $\bar H$ on any logical qubit is implemented by a circuit of $CZ$, $S$, $S^\dagger$, $H$ gates of depth at most $D$.
--
--   Differences from the source:
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - reading: "transversal implementations" along the toric code family → one depth bound $D$ for all distances $d\ge2$ and all target qubits; reason: constant depth in the code distance (footnote 2, p. 35); for each fixed $d$ every such logical gate has some finite-depth circuit of the listed gate types, so the range $d\ge2$ is equivalent to "for all sufficiently large $d$"
--   - reading: intra-block $\overline{CZ}$ "as a circuit of CZ" → a circuit of $CZ$ gates and single-qubit $Z$ gates; reason: the intra-block construction (Eq. (113), p. 39) replaces colliding $CZ$ gates by $Z$ operators and acts "up to a $\bar Z$ logical", corrected by $Z$ gates
--   - reading: the addressable $\bar H$ of Eq. (174), equal to $\bar H$ up to the phase $e^{-i\pi/4}$ of Eq. (126) → exact equality on the logical basis states; reason: a global phase $e^{i\pi/4}$ is the single-qubit circuit $(HS)^3$, so exact and up-to-phase implementations are equivalent
--   - encoding: the toric code $TC=I_x\otimes I^y$ with its logical basis → the logical $\bar X$ representatives $L^x=l^1_x\otimes l_{y1}$, $L^y=l^0_x\otimes l_{y0}$ dual to (143); reason: logical basis states depend only on the dual cohomology basis, determined by (143)
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Section IV B 1, p. 34

import Mathlib
import Definitions.hex_62.hex_ec.Def_ChainMapHierarchy_ToricCodes

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Main result: full Clifford group in the 2D toric code** (Section IV B 1),
arXiv:2609.02999v1, p. 34.

For every number `N ≥ 1` of blocks of the 2D toric code (logical qubits `(b, x)`, `(b, y)`
labeled by their `Z̄` logicals, Eq. (143)) there is a depth `D` such that for every distance
`d ≥ 2`:
* `S̄` on any logical qubit is implemented by a circuit of `CZ`, `S` and `S†` gates of depth `≤ D`;
* `CZ̄` on any pair of distinct logical qubits (in the same or different blocks) by a circuit of
  `CZ` gates (with single-qubit `Z` corrections) of depth `≤ D`;
* `CNOT̄` on any ordered pair of distinct logical qubits by a circuit of `CNOT` gates of depth
  `≤ D`;
* the addressable `H̄` on any logical qubit by a circuit of `CZ`, `S`, `S†` and `H` gates of depth
  `≤ D`. -/
theorem main_result_2d_toric_clifford (N : ℕ) (hN : 1 ≤ N) :
    ∃ D : ℕ, ∀ d ≥ 2,
      (∀ q : Fin N × Fin 2, ∃ U : Op (Fin N × (tc d).Qubit),
        HasDepthAtMost (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g) D U ∧
          Implements (blockLogState (tc d) (tcXrep d) N) U (sOp q)) ∧
      (∀ q q' : Fin N × Fin 2, q ≠ q' → ∃ U : Op (Fin N × (tc d).Qubit),
        HasDepthAtMost (fun g => IsCZGate g ∨ IsZGate g) D U ∧
          Implements (blockLogState (tc d) (tcXrep d) N) U (czOp q q')) ∧
      (∀ q q' : Fin N × Fin 2, q ≠ q' → ∃ U : Op (Fin N × (tc d).Qubit),
        HasDepthAtMost IsCNOTGate D U ∧
          Implements (blockLogState (tc d) (tcXrep d) N) U (cnotOp q q')) ∧
      (∀ q : Fin N × Fin 2, ∃ U : Op (Fin N × (tc d).Qubit),
        HasDepthAtMost (fun g => IsCZGate g ∨ IsSGate g ∨ IsSdagGate g ∨ IsHGate g) D U ∧
          Implements (blockLogState (tc d) (tcXrep d) N) U (hOp q)) := by sorry

end ChainMapHierarchy
