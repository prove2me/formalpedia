-- Prove2me | Theorems.hex_18.hex_8a.Thm_LateralTheory_E_IdemCoverPf_ann_alg
-- name    : LateralTheory.E.IdemCoverPf.ann_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:09.931151+00:00
-- url     : https://prove2.me/theorems/188a7e62-40ac-5949-aa13-a2ade9fc6e80
-- title:
--   Idem Cover Pf: ann alg
-- statement:
--   The Idem Cover Pf construction uses the ann alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L44-L54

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

theorem LateralTheory.E.IdemCoverPf.ann_alg (t : D C) (c : C) (h : t * algebraMap C (D C) c = 0) : t * (1 - Ei c) = 0 := by sorry
