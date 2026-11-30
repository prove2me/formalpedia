-- Prove2me | Theorems.hex_05.hex_ea.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafRelHoc_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafRelHoc_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:29.390239+00:00
-- url     : https://prove2.me/theorems/05eaf10e-cdec-5e91-b4d1-d71b9c4c2974
-- title:
--   Tube Cut: Leaf Rel Hoc of
-- statement:
--   The Tube Cut construction uses the Leaf Rel Hoc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRelHocPfX.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRelHocPfX.lean#L57-L63

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelHocPfX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafRelHoc_of (hL : LeafLevel) (hS : LeafSum) (hB : LeafRelLev) : LeafRelHoc := by sorry
