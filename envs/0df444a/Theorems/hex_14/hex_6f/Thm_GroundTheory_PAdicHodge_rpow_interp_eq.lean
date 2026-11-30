-- Prove2me | Theorems.hex_14.hex_6f.Thm_GroundTheory_PAdicHodge_rpow_interp_eq
-- name    : GroundTheory.PAdicHodge.rpow_interp_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:53:08.08491+00:00
-- url     : https://prove2.me/theorems/146ffeb6-0ae0-4bf8-8ccf-74eeb98eb5f4
-- title:
--   PAdic Hodge: rpow interp eq
-- statement:
--   The PAdic Hodge construction uses the rpow interp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L13-L16

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace

theorem GroundTheory.PAdicHodge.rpow_interp_eq {a b t c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (1 - t) * b ^ t) ^ c = (a ^ c) ^ (1 - t) * (b ^ c) ^ t := by sorry
