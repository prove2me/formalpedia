-- Prove2me | Theorems.hex_2a.hex_e4.Thm_MinModulusMission_binary_layer_cubic_incidence_transport
-- name    : MinModulusMission.binary_layer_cubic_incidence_transport
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-22T19:43:02.694913+00:00
-- url     : https://prove2.me/theorems/2ae4dd42-273b-4fed-8fac-0657bde472db
-- title:
--   Cubic relations transport anchored binary-layer fibers bijectively and give residual bridges
-- statement:
--   Let $g$ be a tuple in an abelian group, $m,j\ge0$, and let $F_{m,j+1}(x)$ be the live binary-layer fiber whose sources $(y,S)$ have $y\in C_{j+1}$, $|S|=m+2$, value $2y+\sum_{i\in S}g_i=x$, and $x\notin C_m+2C_{j+2}$.
--
--   Suppose $2g_a+g_u=2g_b+g_v$. The number of sources in this fiber with $y-g_a\in C_j$ and $u\in S$ equals the number with $y-g_b\in C_j$ and $v\in S$. This is an exact incidence transport, without validity, parity, or finiteness assumptions on the ambient group.
--
--   Moreover, let $r,s$ lie in the same fiber, with $r_1-g_a\in C_j$, $u\in r_2$, and $v\in s_2$. There is a source $q$ in that fiber whose residual intersects both $r_2$ and $s_2$. Thus a common cubic anchor value produces a path of length at most two using shared residual coordinates. In particular, distinct components of the inherited-collision graph cannot have intersecting sets of cubic anchor values. This does not assert that cubic exchanges generate all inherited components or bound their total merging cost.

import Definitions.hex_27.hex_06.Def_MinModulusBinaryLayerData
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical Pointwise

theorem MinModulusMission.binary_layer_cubic_incidence_transport
    {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : Fin n → G) (a b u v : Fin n) (m j : ℕ) (x : G)
    (he : 2 • g a+g u=2 • g b+g v) :
    (((BinaryLayerExport.fiber g m (j+1) x).filter
        (fun r => r.1-g a ∈ BinaryLayerExport.cover g univ j ∧ u ∈ r.2)).card =
      ((BinaryLayerExport.fiber g m (j+1) x).filter
        (fun r => r.1-g b ∈ BinaryLayerExport.cover g univ j ∧ v ∈ r.2)).card) ∧
    (∀ r s : G × Finset (Fin n),
      r ∈ BinaryLayerExport.fiber g m (j+1) x →
      s ∈ BinaryLayerExport.fiber g m (j+1) x →
      r.1-g a ∈ BinaryLayerExport.cover g univ j → u ∈ r.2 → v ∈ s.2 →
      ∃ q ∈ BinaryLayerExport.fiber g m (j+1) x,
        (r.2 ∩ q.2).Nonempty ∧ (q.2 ∩ s.2).Nonempty) := by sorry
