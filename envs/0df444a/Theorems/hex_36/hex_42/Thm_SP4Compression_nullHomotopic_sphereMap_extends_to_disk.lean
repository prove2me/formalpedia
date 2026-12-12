-- Prove2me | Theorems.hex_36.hex_42.Thm_SP4Compression_nullHomotopic_sphereMap_extends_to_disk
-- name    : SP4Compression.nullHomotopic_sphereMap_extends_to_disk
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-12T05:17:40.006439+00:00
-- url     : https://prove2.me/theorems/36421be8-ca55-5200-a2f9-3ff821b3e764
-- title:
--   A null-homotopic sphere map extends over the disk
-- statement:
--   Point-set-topology core of the weak-contractibility ⇒ sphere-fillability bridge. If a continuous sphere map $a : S^{n-1} \to Y$ is null-homotopic (homotopic to a constant map), then it extends over the closed unit disc $D^n$: there is $e : D^n \to Y$ with $e|_{\partial D^n} = a$.
--
--   Given a homotopy $H$ from $a$ to the constant map at $z$, take the radial cone $e(x) = H(1-\|x\|, x/\|x\|)$ for $x \neq 0$ and $e(0) = z$; continuity at the origin follows from compactness of the sphere together with $H(1,\cdot) = z$. Mathlib has no nullhomotopic-extends-to-cone API, so only the statement is transplanted here.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press (2002), §4.1 (compression criterion, change of basepoint) and §4.2; Mathlib Topology/Homotopy/HomotopyGroup (GeneralizedLoop, HomotopyGroup.Pi, homotopyGroupEquivZerothHomotopyOfIsEmpty).

import Mathlib.Topology.Homotopy.Basic
import Definitions.hex_60.hex_38.Def_OAIQWUFI001

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Point-set-topology core of the weakly-contractible ⇒ sphere-fillable bridge.

A null-homotopic sphere map extends over the closed unit disk.  Given a
homotopy `H` from `a` to the constant map at `z`, one takes the radial cone
`e(x) = H(1 - ‖x‖, x / ‖x‖)` for `x ≠ 0` and `e(0) = z`; continuity at the
origin follows from compactness of the sphere and `H(1, ·) = z`.

Mathlib has no `nullhomotopic-extends-to-cone` API, so only the statement is
transplanted here. -/
theorem nullHomotopic_sphereMap_extends_to_disk (Y : Type v) [TopologicalSpace Y] :
    ∀ n (a : C(OAI.UniversalFInfinity.Cellular.Sphere n, Y)),
      (∃ z : Y, Nonempty (a.Homotopic (ContinuousMap.const _ z))) →
      ∃ e : C(OAI.UniversalFInfinity.Cellular.Disk n, Y),
        ∀ x, e (OAI.UniversalFInfinity.Cellular.boundary n x) = a x := by
  sorry

end SP4Compression
