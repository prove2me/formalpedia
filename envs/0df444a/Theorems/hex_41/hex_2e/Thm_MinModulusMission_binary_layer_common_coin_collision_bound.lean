-- Prove2me | Theorems.hex_41.hex_2e.Thm_MinModulusMission_binary_layer_common_coin_collision_bound
-- name    : MinModulusMission.binary_layer_common_coin_collision_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-22T18:29:11.775429+00:00
-- url     : https://prove2.me/theorems/412ef82b-1fb6-43e0-a9c6-1a9c532600ee
-- title:
--   Common original coins charge binary-layer collisions to the preceding layer
-- statement:
--   Let $g$ be an $n$-tuple in a finite abelian group, and let $m,j\ge0$. Write $C_k$ for the set of distinct sums of exactly $k$ tuple entries. In the binary layer with squarefree residual size $m+2$ and halved degree $j+1$, let $F_{m,j+1}(x)$ consist of sources $(y,S)$ satisfying $y\in C_{j+1}$, $|S|=m+2$, $2y+\sum_{s\in S}g_s=x$, and $x\notin C_m+2C_{j+2}$.
--
--   For each original coordinate $i$, restrict this fiber to sources from which $g_i$ can be removed from the halved value:
--   $$F_i(x)=\{(y,S)\in F_{m,j+1}(x): y-g_i\in C_j\}.$$
--   Let $P_{m,j}$ be the collision-pair count in the preceding halved layer, with the same squarefree residual size. Then
--   $$\sum_{i=1}^n\sum_x\binom{|F_i(x)|}{2}\le nP_{m,j}.$$
--   The left side counts a collision once for each common removable original coordinate. In particular, at $j=1$, it controls the common-coin part of the $C_2$ collision count by the $C_1$ collision count. No validity, cyclicity, or injectivity of doubling is assumed.
--
--   Pairs with no common removable coin are outside this estimate. This theorem alone does not bound the full binary moment loss or close a min-modulus mission obligation.

import Definitions.hex_27.hex_06.Def_MinModulusBinaryLayerData
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical Pointwise

theorem MinModulusMission.binary_layer_common_coin_collision_bound
    {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (g : Fin n → G) (m j : ℕ) :
    (∑ i : Fin n, ∑ x : G,
      ((BinaryLayerExport.fiber g m (j+1) x).filter
        (fun r => r.1-g i ∈ BinaryLayerExport.cover g univ j)).card.choose 2) ≤
      n * BinaryLayerExport.collisions g m j := by sorry
