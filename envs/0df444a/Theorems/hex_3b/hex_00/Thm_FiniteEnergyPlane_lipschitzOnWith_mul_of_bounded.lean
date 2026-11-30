-- Prove2me | Theorems.hex_3b.hex_00.Thm_FiniteEnergyPlane_lipschitzOnWith_mul_of_bounded
-- name    : FiniteEnergyPlane.lipschitzOnWith_mul_of_bounded
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T17:27:18.711031+00:00
-- url     : https://prove2.me/theorems/3b003160-81bb-45e2-91cb-e6663b5527e1
-- title:
--   Product of bounded Lipschitz maps on a set is Lipschitz
-- statement:
--   Let $X$ be a pseudometric space, $R$ a (non-unital) seminormed ring and $s\subseteq X$. If $u,v:X\to R$ are $K_u$- and $K_v$-Lipschitz on $s$ and $\|u\|\le M_u$, $\|v\|\le M_v$ on $s$, then $x\mapsto u(x)v(x)$ is $(M_uK_v+M_vK_u)$-Lipschitz on $s$.
--
--   This is the Lipschitz analogue of the Leibniz rule, for products of bounded coefficients and maps on a region.
--
--   **Formalization Note** Constants are in `ℝ≥0`. Mathlib's `LipschitzOnWith.mul` is a different statement: it concerns multiplication in normed groups.
-- source:
--   Standard

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace FiniteEnergyPlane

open scoped NNReal

/-- On a set `s`, the product of two bounded Lipschitz maps into a normed ring is Lipschitz:
if `u`, `v` are `Kᵤ`-, `Kᵥ`-Lipschitz on `s` with `‖u‖ ≤ Mᵤ`, `‖v‖ ≤ Mᵥ` there, then `u * v` is
`(Mᵤ Kᵥ + Mᵥ Kᵤ)`-Lipschitz on `s`. -/
theorem lipschitzOnWith_mul_of_bounded {X R : Type*} [PseudoMetricSpace X]
    [NonUnitalSeminormedRing R] {u v : X → R} {s : Set X} {Ku Kv Mu Mv : ℝ≥0}
    (hu : LipschitzOnWith Ku u s) (hv : LipschitzOnWith Kv v s) (hMu : ∀ x ∈ s, ‖u x‖ ≤ Mu)
    (hMv : ∀ x ∈ s, ‖v x‖ ≤ Mv) :
    LipschitzOnWith (Mu * Kv + Mv * Ku) (fun x => u x * v x) s := by
  sorry

end FiniteEnergyPlane
