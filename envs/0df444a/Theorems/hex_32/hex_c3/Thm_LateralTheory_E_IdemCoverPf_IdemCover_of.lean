-- Prove2me | Theorems.hex_32.hex_c3.Thm_LateralTheory_E_IdemCoverPf_IdemCover_of
-- name    : LateralTheory.E.IdemCoverPf.IdemCover_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:10.730149+00:00
-- url     : https://prove2.me/theorems/32c3645b-186e-5dd2-8a2a-6b8f5aa2324b
-- title:
--   Idem Cover Pf: Idem Cover of
-- statement:
--   The Idem Cover Pf construction uses the Idem Cover of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L160-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L160-L167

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

theorem LateralTheory.E.IdemCoverPf.IdemCover_of : LateralTheory.E.DomCoverPf.IdemCover := by sorry
