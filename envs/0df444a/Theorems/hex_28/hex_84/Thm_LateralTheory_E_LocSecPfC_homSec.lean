-- Prove2me | Theorems.hex_28.hex_84.Thm_LateralTheory_E_LocSecPfC_homSec
-- name    : LateralTheory.E.LocSecPfC.homSec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:42.105573+00:00
-- url     : https://prove2.me/theorems/2884da41-bd14-5a1a-974a-38625316ee3d
-- title:
--   Loc Sec Pf C: hom Sec
-- statement:
--   The Loc Sec Pf C construction uses the hom Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfC.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSecPfC.lean#L26-L31

import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB
import Definitions.hex_09.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfC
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
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPfC
variable (R : Type) [CommRing R] (X : Scheme.{0})

theorem LateralTheory.E.LocSecPfC.homSec : LateralTheory.E.LocSecPfB.HomSec := by sorry
