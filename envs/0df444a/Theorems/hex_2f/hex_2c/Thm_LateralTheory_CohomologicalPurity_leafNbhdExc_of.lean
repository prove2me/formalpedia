-- Prove2me | Theorems.hex_2f.hex_2c.Thm_LateralTheory_CohomologicalPurity_leafNbhdExc_of
-- name    : LateralTheory.CohomologicalPurity.leafNbhdExc_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:51.924282+00:00
-- url     : https://prove2.me/theorems/2f2ccf02-78b1-58a9-913b-53d57fd2dda4
-- title:
--   Cohomological Purity: leaf Nbhd Exc of
-- statement:
--   The Cohomological Purity construction uses the leaf Nbhd Exc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbhdExcPf.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbhdExcPf.lean#L72-L80

import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf
import Definitions.hex_ef.hex_63.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbhdExcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.leafNbhdExc_of (hE : LeafExc) : LeafNbhdExc := by sorry
