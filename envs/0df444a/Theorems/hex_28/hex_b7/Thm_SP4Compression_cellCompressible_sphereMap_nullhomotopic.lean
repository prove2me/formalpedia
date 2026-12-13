-- Prove2me | Theorems.hex_28.hex_b7.Thm_SP4Compression_cellCompressible_sphereMap_nullhomotopic
-- name    : SP4Compression.cellCompressible_sphereMap_nullhomotopic
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-12T05:17:43.556002+00:00
-- url     : https://prove2.me/theorems/28b7a37a-42b6-5524-a21f-c0e68de0ea8d
-- title:
--   Cell compressibility implies every sphere map is null-homotopic
-- statement:
--   Algebraic-topology core of the weak-contractibility ⇒ sphere-fillability bridge. Assume $Y$ is compressible at a chosen base point $y$: every based generalized $n$-loop $I^n \to Y$ sending the cube boundary to $y$ is homotopic relative to the boundary to the constant loop at $y$ (equivalently Mathlib's cubical homotopy groups $\pi_n(Y,y)$ all vanish; the case $n=0$ says $Y$ is path-connected). Then every continuous map of the sphere $S^{n-1} \to Y$ is null-homotopic, i.e. homotopic to a constant map.
--
--   The proof needs (i) change of basepoint along a path from the sphere map's image back to $y$ (possible because $\pi_1$ vanishes and $Y$ is path-connected) and (ii) the homeomorphism between the cubical boundary model $I^n/\partial I^n$ and the sup-norm sphere. Neither change-of-basepoint for $\pi_n$ nor the cube/sphere quotient homeomorphism is available in this Mathlib, so only the statement is transplanted here.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press (2002), §4.1 (compression criterion, change of basepoint) and §4.2; Mathlib Topology/Homotopy/HomotopyGroup (GeneralizedLoop, HomotopyGroup.Pi, homotopyGroupEquivZerothHomotopyOfIsEmpty).

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Algebraic-topology core of the weakly-contractible ⇒ sphere-fillable bridge.

`CellCompressible Y y` is `πₙ(Y, y) = 0` for every `n` in the cubical model
(and `n = 0` says `Y` is path-connected, via `homotopyGroupEquivZerothHomotopyOfIsEmpty`).
The conclusion says every unbased sphere map `S^{n-1} → Y` is null-homotopic.

The step needs (i) change-of-basepoint along a path from the sphere map's image
back to `y` (possible because `π₁` vanishes and `Y` is path connected), and
(ii) the homeomorphism between the cubical boundary model `I^n/∂I^n` and the
sup-norm sphere `sphere (0 : Fin n → ℝ) 1`.  Neither change-of-basepoint for
`πₙ` nor the cube/sphere quotient homeomorphism exists in this Mathlib, so
only the statement is transplanted here. -/
theorem cellCompressible_sphereMap_nullhomotopic (Y : Type v) [TopologicalSpace Y] (y : Y)
    (hcell : CellCompressible Y y) :
    ∀ n (a : C(OAI.UniversalFInfinity.Cellular.Sphere n, Y)),
      ∃ z : Y, Nonempty (a.Homotopic (ContinuousMap.const _ z)) := by
  sorry

end SP4Compression
