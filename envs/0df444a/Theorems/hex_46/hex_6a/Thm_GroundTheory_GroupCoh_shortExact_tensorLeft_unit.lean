-- Prove2me | Theorems.hex_46.hex_6a.Thm_GroundTheory_GroupCoh_shortExact_tensorLeft_unit
-- name    : GroundTheory.GroupCoh.shortExact_tensorLeft_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T07:50:33.787611+00:00
-- url     : https://prove2.me/theorems/466aa3f5-7889-55a8-83d7-53537c2a3b01
-- title:
--   Group Coh: short Exact tensor Left unit
-- statement:
--   The Group Coh construction uses the short Exact tensor Left unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCupUnit.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateCupUnit.lean#L28-L30

import Mathlib
import Definitions.hex_de.hex_8b.Def_GroundTheory_TateCohomology_CupTate
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_19.hex_79.Def_GroundTheory_TateCohomology_TateCupUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory MonoidalCategory
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (E : ShortComplex (Rep.{u} k G))
variable {E}

theorem GroundTheory.GroupCoh.shortExact_tensorLeft_unit (hE : E.ShortExact) :
    (E.map (tensorLeft (𝟙_ (Rep.{u} k G)))).ShortExact := by sorry
