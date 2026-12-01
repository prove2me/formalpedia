-- Prove2me | solution 1 for Panoptic.empata_con_dos_en_un_medio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:07:27.143515+00:00
-- url     : https://prove2.me/submissions/299ad26f-056f-43f7-964f-e13c0ee7b1f3

import Definitions.hex_6c.hex_c1.Def_PanopticTecho
import Definitions.hex_94.hex_99.Def_PanopticUmbral
import Theorems.hex_41.hex_ff.Thm_Panoptic_iou_testigo

set_option autoImplicit true
open Panoptic
open Finset
namespace Panoptic
theorem _root_.solution :
    ∃ (P A B : Finset ℕ), Disjoint A B ∧ (1 : ℝ) / 2 ≤ iou P A ∧ (1 : ℝ) / 2 ≤ iou P B := by
  refine ⟨{1, 2, 3, 4}, {1, 2}, {3, 4}, by decide, ?_, ?_⟩
  · rw [show iou ({1,2,3,4} : Finset ℕ) {1,2} = iou ({1,2} : Finset ℕ) {1,2,3,4} by
      unfold iou; rw [Finset.inter_comm, Finset.union_comm]]
    rw [iou_testigo]
  · rw [show iou ({1,2,3,4} : Finset ℕ) {3,4} = 1 / 2 by
      unfold iou; norm_num]
end Panoptic
