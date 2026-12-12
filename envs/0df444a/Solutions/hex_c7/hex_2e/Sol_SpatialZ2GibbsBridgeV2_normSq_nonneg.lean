-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.normSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:55:07.267631+00:00
-- url     : https://prove2.me/submissions/9a84407d-4d7e-4601-92a6-0841a255d577

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_e3.hex_68.Thm_SpatialZ2GibbsBridgeV2_sq_nonneg
import Theorems.hex_b3.hex_4c.Thm_SpatialZ2GibbsBridgeV2_sumRange_nonneg

open SpatialZ2GibbsBridgeV2

theorem solution (d : Nat) (u : Nat → Int) : 0 ≤ normSq d u := by
  apply sumRange_nonneg
  intro i _
  exact sq_nonneg (u i)
