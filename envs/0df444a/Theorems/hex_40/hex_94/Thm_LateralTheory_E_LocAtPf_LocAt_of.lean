-- Prove2me | Theorems.hex_40.hex_94.Thm_LateralTheory_E_LocAtPf_LocAt_of
-- name    : LateralTheory.E.LocAtPf.LocAt_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:13.921253+00:00
-- url     : https://prove2.me/theorems/40946a60-ba28-5c42-ac16-4aedc691e378
-- title:
--   Loc At Pf: Loc At of
-- statement:
--   The Loc At Pf construction uses the Loc At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocAtPf.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocAtPf.lean#L134-L136

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_1f.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LocAtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.LocAtPf
variable {A : Type} [CommRing A] (S : Submonoid A)
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]

theorem LateralTheory.E.LocAtPf.LocAt_of : LateralTheory.E.SHExistsPf.LocAt := by sorry
