-- Prove2me | Theorems.hex_10.hex_9c.Thm_BaseChangeColon_BC_flat_colon
-- name    : BaseChangeColon.BC.flat_colon
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:24:37.83929+00:00
-- url     : https://prove2.me/theorems/109c401b-80f3-4527-89c0-25728df2f9b7
-- title:
--   BC: flat colon
-- statement:
--   The BC construction uses the flat colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/FlatColon.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/FlatColon.lean#L7-L38

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_WeilBound_CoreStatements_IdealCycleValues_FlatColon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial

theorem BaseChangeColon.BC.flat_colon {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
    (I : Ideal R) (x : R) :
    (I.map (algebraMap R R')).colon {algebraMap R R' x} = (I.colon {x}).map (algebraMap R R') := by sorry
