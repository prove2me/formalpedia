-- Prove2me | Theorems.hex_41.hex_ff.Thm_Panoptic_iou_testigo
-- name    : Panoptic.iou_testigo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:26.531523+00:00
-- url     : https://prove2.me/theorems/41ff773e-76c8-5d53-a3d5-21b19b212c9c
-- title:
--   Panoptic: iou testigo
-- statement:
--   El testigo: dos anotaciones disjuntas y una predicción que empata el umbral
--   con las dos.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticUmbral.lean#L40-L42
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticUmbral.lean#L40-L42

import Definitions.hex_6c.hex_c1.Def_PanopticTecho
import Definitions.hex_94.hex_99.Def_PanopticUmbral
set_option autoImplicit true
open Panoptic
open Finset

theorem Panoptic.iou_testigo : iou ({1, 2} : Finset ℕ) ({1, 2, 3, 4} : Finset ℕ) = 1 / 2 := by sorry
