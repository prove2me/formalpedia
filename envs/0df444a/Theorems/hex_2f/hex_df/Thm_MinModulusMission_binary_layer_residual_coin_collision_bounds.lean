-- Prove2me | Theorems.hex_2f.hex_df.Thm_MinModulusMission_binary_layer_residual_coin_collision_bounds
-- name    : MinModulusMission.binary_layer_residual_coin_collision_bounds
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-22T19:22:00.089412+00:00
-- url     : https://prove2.me/theorems/2fdfeb5a-08cb-4c0d-b0c4-88f8604bb4c1
-- title:
--   Shared residual coins charge collisions to the preceding degree, with the singleton boundary
-- statement:
--   Let $g$ be an $n$-tuple in a finite abelian group and let $m,j\ge0$. Write $C_j$ for the set of distinct sums of $j$ entries. Let $F_{m,j}(x)$ be the nonlanding binary-layer fiber: its sources are $(y,S)$ with $y\in C_j$, $|S|=m+2$, $2y+\sum_{s\in S}g_s=x$, and $x\notin C_m+2C_{j+1}$. Let $P_{m,j}=\sum_x\binom{|F_{m,j}(x)|}{2}$.
--
--   Restrict the upper fiber to sources whose squarefree residual contains coordinate $i$. Then
--   $$\sum_i\sum_x\binom{|\{(y,S)\in F_{m+1,j}(x):i\in S\}|}{2}\le nP_{m,j}.$$
--   This counts collisions with a common residual coordinate, with multiplicity equal to the number of such coordinates.
--
--   The boundary with exactly two residual coordinates has a different target. Define the unrestricted singleton-residual fiber
--   $$U_j(x)=\{(y,S):y\in C_j,\ |S|=1,\ 2y+\sum_{s\in S}g_s=x\}.$$
--   Then
--   $$\sum_i\sum_x\binom{|\{(y,S)\in F_{0,j}(x):i\in S\}|}{2}\le n\sum_x\binom{|U_j(x)|}{2}.$$
--   There is no nonlanding exclusion on $U_j$. No validity, cyclicity, or injectivity of doubling is required. These estimates do not bound the remaining collisions or establish the uniform min-modulus budget.

import Definitions.hex_27.hex_06.Def_MinModulusBinaryLayerData
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical Pointwise

theorem MinModulusMission.binary_layer_residual_coin_collision_bounds
    {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (g : Fin n → G) (m j : ℕ) :
    ((∑ i : Fin n, ∑ x : G,
      ((BinaryLayerExport.fiber g (m+1) j x).filter
        (fun r => i ∈ r.2)).card.choose 2) ≤ n * BinaryLayerExport.collisions g m j) ∧
    ((∑ i : Fin n, ∑ x : G,
      ((BinaryLayerExport.fiber g 0 j x).filter
        (fun r => i ∈ r.2)).card.choose 2) ≤
      n * ∑ x : G,
        (((BinaryLayerExport.cover g univ j) ×ˢ univ.powersetCard 1).filter
          (fun r => BinaryLayerExport.value g r=x)).card.choose 2) := by sorry
