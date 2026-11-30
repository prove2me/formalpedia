-- Prove2me | Theorems.hex_25.hex_ec.Thm_LateralTheory_E_LeafExcRingPf2_leafPb
-- name    : LateralTheory.E.LeafExcRingPf2.leafPb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:06.821138+00:00
-- url     : https://prove2.me/theorems/25ec9eb8-f31c-5d42-a03a-5c8b5e135a5e
-- title:
--   Leaf Exc Ring Pf2: leaf Pb
-- statement:
--   The Leaf Exc Ring Pf2 construction uses the leaf Pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingOf.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingOf.lean#L29-L31

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf2
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf

theorem LateralTheory.E.LeafExcRingPf2.leafPb : LeafPb := by sorry
