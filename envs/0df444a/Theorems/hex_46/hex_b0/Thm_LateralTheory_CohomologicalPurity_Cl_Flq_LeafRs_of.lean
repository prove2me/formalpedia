-- Prove2me | Theorems.hex_46.hex_b0.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_LeafRs_of
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.LeafRs_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:33:53.98284+00:00
-- url     : https://prove2.me/theorems/46b0fbff-7c91-55ee-9737-f5c195607377
-- title:
--   Flq: Leaf Rs of
-- statement:
--   The Flq construction uses the Leaf Rs of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFlqPf.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFlqPf.lean#L43-L51

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq

theorem LateralTheory.CohomologicalPurity.Cl.Flq.LeafRs_of : LeafRs := by sorry
