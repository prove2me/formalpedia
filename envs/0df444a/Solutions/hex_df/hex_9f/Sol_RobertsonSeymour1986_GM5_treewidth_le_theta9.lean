-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.treewidth_le_theta9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:30:52.744035+00:00
-- url     : https://prove2.me/submissions/7860b7fc-bd32-4e8c-8742-385bef9137bf

import Mathlib
import Definitions.hex_7f.hex_53.Def_RobertsonSeymour1986_GM5_NoGridMinor
import Definitions.hex_37.hex_6a.Def_RobertsonSeymour1986_GM5_Params
import Definitions.hex_52.hex_94.Def_RobertsonSeymour1986_GM5_TreewidthLE
import Theorems.hex_79.hex_66.Thm_SeymourThomas1993_haven_of_not_treewidth_le
import Theorems.hex_a2.hex_63.Thm_RobertsonSeymour1986_GM5_ExGrid_grid_minor_of_haven
import Theorems.hex_39.hex_52.Thm_RobertsonSeymour1986_GM5_ExGrid_kbig_le_theta9

open RobertsonSeymour1986.GM5

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (θ : ℕ) (hθe : Even θ) (hθ6 : 6 ≤ θ) (hG : NoGridMinor θ G) :
    TreewidthLE G (theta9 θ) := by
  by_contra hw
  obtain ⟨β, hβ⟩ := SeymourThomas1993.haven_of_not_treewidth_le G (theta9 θ) hw
  exact hG (ExGrid.grid_minor_of_haven θ (by omega) G (theta9 θ + 2) β hβ
    (ExGrid.kbig_le_theta9 θ hθe hθ6))
