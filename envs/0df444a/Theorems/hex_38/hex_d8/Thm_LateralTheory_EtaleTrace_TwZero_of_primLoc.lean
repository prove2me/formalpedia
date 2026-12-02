-- Prove2me | Theorems.hex_38.hex_d8.Thm_LateralTheory_EtaleTrace_TwZero_of_primLoc
-- name    : LateralTheory.EtaleTrace.TwZero_of_primLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:31.746246+00:00
-- url     : https://prove2.me/theorems/38d8a28b-ebee-55c1-8577-114bb2f02248
-- title:
--   Etale Trace: Tw Zero of prim Loc
-- statement:
--   The Etale Trace construction uses the Tw Zero of prim Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfGlue.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfGlue.lean#L24-L32

import Definitions.hex_63.hex_77.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfLocalTwist
import Definitions.hex_81.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.TwZero_of_primLoc (hTw : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hP : PrimLoc) : TwZero := by sorry
