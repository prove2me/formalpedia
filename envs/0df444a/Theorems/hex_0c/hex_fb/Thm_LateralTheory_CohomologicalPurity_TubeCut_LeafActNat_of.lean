-- Prove2me | Theorems.hex_0c.hex_fb.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafActNat_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafActNat_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:07.814675+00:00
-- url     : https://prove2.me/theorems/0cfb02f9-842a-5920-9034-eb2a196fa0f3
-- title:
--   Tube Cut: Leaf Act Nat of
-- statement:
--   The Tube Cut construction uses the Leaf Act Nat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActNatPf.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActNatPf.lean#L18-L36

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_3d.hex_b1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActNatPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafActNat_of : LeafActNat := by sorry
