-- Prove2me | Theorems.hex_06.hex_bc.Thm_LateralTheory_EWeil_AbsorbPf_Absorb_of
-- name    : LateralTheory.EWeil.AbsorbPf.Absorb_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:36:50.488873+00:00
-- url     : https://prove2.me/theorems/06bc036d-3c93-5682-9f88-120d18ee759a
-- title:
--   Absorb Pf: Absorb of
-- statement:
--   The Absorb Pf construction uses the Absorb of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AbsorbPf.lean#L127-L128

import Definitions.hex_b7.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_AbsorbPf
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Theorems.hex_f6.hex_59.Thm_LateralTheory_E_AbsorbPf_Absorb_of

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
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AbsorbPf

theorem LateralTheory.EWeil.AbsorbPf.Absorb_of (hM : Model) (hP : Pair) (hC : Coeq) : LateralTheory.E.ColimPf.Absorb := by sorry
