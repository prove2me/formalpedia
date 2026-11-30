-- Prove2me | Theorems.hex_3e.hex_48.Thm_LateralTheory_E_longPfSes_ses
-- name    : LateralTheory.E.longPfSes.ses
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:08:53.924021+00:00
-- url     : https://prove2.me/theorems/3e48253c-e49a-5389-a60c-115e23437e74
-- title:
--   long Pf Ses: ses
-- statement:
--   The long Pf Ses construction uses the ses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPfSes.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/longPfSes.lean#L120-L121

import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_longPf
import Definitions.hex_3b.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_longPfSes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.longPfSes
open LateralTheory.E.CxDescPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.longPfSes.ses : LateralTheory.E.longPf.Ses := by sorry
