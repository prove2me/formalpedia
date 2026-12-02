-- Prove2me | Theorems.hex_0c.hex_8e.Thm_LateralTheory_EtaleTrace_tz_sec_eq_of_loc
-- name    : LateralTheory.EtaleTrace.tz_sec_eq_of_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:31.588163+00:00
-- url     : https://prove2.me/theorems/0c8e5f88-6136-5b1f-ac3e-5065df994f3e
-- title:
--   Etale Trace: tz sec eq of loc
-- statement:
--   The Etale Trace construction uses the tz sec eq of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfGlue.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfGlue.lean#L8-L11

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

theorem LateralTheory.EtaleTrace.tz_sec_eq_of_loc {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} (y z : Sec F U)
    (h : Loc U fun V g => Sec.res g y = Sec.res g z) : y = z := by sorry
