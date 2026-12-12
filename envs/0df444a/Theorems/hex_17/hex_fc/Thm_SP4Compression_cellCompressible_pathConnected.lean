-- Prove2me | Theorems.hex_17.hex_fc.Thm_SP4Compression_cellCompressible_pathConnected
-- name    : SP4Compression.cellCompressible_pathConnected
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-12T12:12:19.860052+00:00
-- url     : https://prove2.me/theorems/17fc0f70-f7ab-5099-af88-9a05422e5a2e
-- title:
--   Cell compressibility in degree zero implies path connectedness
-- statement:
--   Degree zero of cell-compressibility is path-connectedness. Assume that $Y$ is compressible at a point $y$: every generalized $n$-loop $I^n \to Y$ sending the cube boundary to $y$ is homotopic relative to the boundary to the constant loop at $y$. In degree $n=0$ this says that the zeroth cubical homotopy group $\pi_0(Y,y)$ is a singleton. Since $y$ witnesses nonemptiness, $Y$ is path connected. The proof uses Mathlib's equivalence between $\pi_0(Y,y)$ and the zeroth homotopy type together with the characterization of path-connected spaces by a nonempty and subsingleton zeroth homotopy type.
-- source:
--   A. Hatcher, Algebraic Topology (2002), §4.1; Mathlib Topology/Homotopy/HomotopyGroup.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Degree zero of cell-compressibility is path-connectedness.  `hcell 0` says every
`0`-dimensional generalized loop is homotopic to the constant loop; equivalently the
zeroth homotopy group is a singleton.  Via `pi0EquivZerothHomotopy` this is exactly
`Subsingleton (ZerothHomotopy Y)`, and nonemptiness is witnessed by the chosen `y`. -/
theorem cellCompressible_pathConnected (Y : Type v) [TopologicalSpace Y] (y : Y)
    (hcell : CellCompressible Y y) : PathConnectedSpace Y := by
  sorry

end SP4Compression
