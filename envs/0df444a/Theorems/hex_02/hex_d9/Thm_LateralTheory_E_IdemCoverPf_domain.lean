-- Prove2me | Theorems.hex_02.hex_d9.Thm_LateralTheory_E_IdemCoverPf_domain
-- name    : LateralTheory.E.IdemCoverPf.domain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:07.979072+00:00
-- url     : https://prove2.me/theorems/02d9b096-29ca-588e-87ec-77b41687174e
-- title:
--   Idem Cover Pf: domain
-- statement:
--   The Idem Cover Pf construction uses the domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L122-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L122-L147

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
variable (r : Ideal (D C)) [r.IsPrime]
local notation "L" => Localization.AtPrime r

theorem LateralTheory.E.IdemCoverPf.domain : IsDomain L := by sorry
