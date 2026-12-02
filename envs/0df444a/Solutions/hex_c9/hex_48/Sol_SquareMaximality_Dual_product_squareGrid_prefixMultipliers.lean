-- Prove2me | solution 1 for SquareMaximality.Dual.product_squareGrid_prefixMultipliers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:31:26.990262+00:00
-- url     : https://prove2.me/submissions/72b77597-f155-459c-8198-2c1209f9e3ea

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Theorems.hex_15.hex_4e.Thm_SquareMaximality_Dual_squareGrid_connected
import Theorems.hex_93.hex_02.Thm_SquareMaximality_Dual_treeCount_squareGrid
import Theorems.hex_fb.hex_b7.Thm_SquareMaximality_Dual_product_prefixMultipliers
import Theorems.hex_eb.hex_56.Thm_SquareMaximality_Dual_spanningForestCount_eq_treeCount


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    ∏ k ∈ Finset.range (Fintype.card (Fin n × Fin n)),
        wordsPrefixMultiplier (squareGrid n) (squareGridCoord n) k =
      tauRect n n := by
  rw [product_prefixMultipliers]
  rw [spanningForestCount_eq_treeCount (squareGrid_connected hn)]
  exact_mod_cast treeCount_squareGrid n
end SquareMaximality.Dual
