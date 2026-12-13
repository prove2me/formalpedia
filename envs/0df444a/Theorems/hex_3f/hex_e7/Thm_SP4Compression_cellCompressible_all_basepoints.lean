-- Prove2me | Theorems.hex_3f.hex_e7.Thm_SP4Compression_cellCompressible_all_basepoints
-- name    : SP4Compression.cellCompressible_all_basepoints
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-12T11:47:11.573283+00:00
-- url     : https://prove2.me/theorems/3fe72283-b968-5d7b-a386-986dd5cb6cc4
-- title:
--   Cell compressibility transports along paths to all basepoints
-- statement:
--   Change of basepoint for cell-compressibility. Assume $Y$ is compressible at $y$ and path connected. Then $Y$ is compressible at every other point $y'$: for every generalized $n$-loop in $Y$ based at $y'$ there is a relative-boundary homotopy to the constant loop at $y'$.
--
--   In homotopy-group language this transports the vanishing of $\pi_n(Y,y)$ along a path from $y$ to $y'$. The cubical model in this Mathlib does not provide a change-of-basepoint isomorphism for $\pi_n$, so the statement is transplanted here as a clean target for future work.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press (2002), §4.1 (compression criterion, cellular approximation, change of basepoint) and §4.2; Mathlib Topology/Homotopy/HomotopyGroup (GenLoop, HomotopyGroup.Pi, homotopyGroupEquivZerothHomotopyOfIsEmpty, pathConnectedSpace_iff_zerothHomotopy).

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Change of basepoint for cell-compressibility.

If `Y` is compressible at `y` and path connected, then it is compressible at every
other point `y'`.  In homotopy-group language this transports the vanishing of
`πₙ(Y, y)` along a path from `y` to `y'`.  The cubical model in Mathlib has no
change-of-basepoint isomorphism for `πₙ`, so the statement is transplanted here. -/
theorem cellCompressible_all_basepoints (Y : Type v) [TopologicalSpace Y] (y : Y)
    (hcell : CellCompressible Y y) (hpath : PathConnectedSpace Y) :
    ∀ y' : Y, CellCompressible Y y' := by
  sorry

end SP4Compression
