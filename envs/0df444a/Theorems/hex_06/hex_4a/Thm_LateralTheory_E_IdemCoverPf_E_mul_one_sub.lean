-- Prove2me | Theorems.hex_06.hex_4a.Thm_LateralTheory_E_IdemCoverPf_E_mul_one_sub
-- name    : LateralTheory.E.IdemCoverPf.E_mul_one_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:08.084955+00:00
-- url     : https://prove2.me/theorems/064a70af-30d4-5b99-b81b-d39e23b4936c
-- title:
--   Idem Cover Pf: E mul one sub
-- statement:
--   The Idem Cover Pf construction uses the E mul one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L25-L28

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}

theorem LateralTheory.E.IdemCoverPf.E_mul_one_sub (c : C) : Ei c * (1 - Ei c) = 0 := by sorry
