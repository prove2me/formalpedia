-- Prove2me | Theorems.hex_06.hex_04.Thm_LateralTheory_E_LeafChartAffPf_stdAway_pf
-- name    : LateralTheory.E.LeafChartAffPf.stdAway_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:25.648136+00:00
-- url     : https://prove2.me/theorems/06049c64-9450-517f-a370-8e3c74804a4c
-- title:
--   Leaf Chart Aff Pf: std Away pf
-- statement:
--   The Leaf Chart Aff Pf construction uses the std Away pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartAffPf.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartAffPf.lean#L23-L29

import Definitions.hex_5e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartPf
import Definitions.hex_9e.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartAffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafChartAffPf

theorem LateralTheory.E.LeafChartAffPf.stdAway_pf : StdAway := by sorry
