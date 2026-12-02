-- Prove2me | Theorems.hex_36.hex_2a.Thm_LateralTheory_E_LocAtPf_Dg_map_tN
-- name    : LateralTheory.E.LocAtPf.Dg_map_tN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:08.230171+00:00
-- url     : https://prove2.me/theorems/362a0698-2685-5c74-8294-9e3a57669560
-- title:
--   Loc At Pf: Dg map t N
-- statement:
--   The Loc At Pf construction uses the Dg map t N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocAtPf.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocAtPf.lean#L69-L70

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

theorem LateralTheory.E.LocAtPf.Dg_map_tN {a b : DivIdx S} (f : a ⟶ b) (x : A) :
    (Dg S).map f ((tN S).app a x) = (tN S).app b x := by sorry
