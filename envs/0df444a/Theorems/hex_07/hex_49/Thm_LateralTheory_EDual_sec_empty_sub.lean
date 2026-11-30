-- Prove2me | Theorems.hex_07.hex_49.Thm_LateralTheory_EDual_sec_empty_sub
-- name    : LateralTheory.EDual.sec_empty_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:29.592002+00:00
-- url     : https://prove2.me/theorems/0749fc30-49a8-5f3b-a5ce-971341833426
-- title:
--   EDual: sec empty sub
-- statement:
--   The EDual construction uses the sec empty sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleDuality/TASCohSplitPfEmpty.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleDuality/TASCohSplitPfEmpty.lean#L7-L15

import Definitions.hex_c7.hex_48.Def_Development_EtaleCohomology_EtaleDuality_PointClasses
import Definitions.hex_ee.hex_50.Def_Development_EtaleCohomology_EtaleDuality_TASCohSplitPfEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite CochainComplex.HomComplex
open LateralTheory LateralTheory.EDual

theorem LateralTheory.EDual.sec_empty_sub {R : Type} [CommRing R] (G : Shv R) (U : Scheme.{0}) [IsEmpty U] :
    Subsingleton (G.obj.obj (op U)) := by sorry
