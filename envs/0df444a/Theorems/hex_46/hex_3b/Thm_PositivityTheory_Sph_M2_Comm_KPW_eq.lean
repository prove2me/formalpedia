-- Prove2me | Theorems.hex_46.hex_3b.Thm_PositivityTheory_Sph_M2_Comm_KPW_eq
-- name    : PositivityTheory.Sph.M2.Comm.KPW_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:16:28.968132+00:00
-- url     : https://prove2.me/theorems/463b0081-ba84-5299-b8bb-63dff40efb3a
-- title:
--   Comm: KPW eq
-- statement:
--   The Comm construction uses the KPW eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemRangeOfEntries.lean#L209-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemRangeOfEntries.lean#L209-L212

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_07.hex_40.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemRangeOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open PositivityTheory.Sph.M2.Comm
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem PositivityTheory.Sph.M2.Comm.KPW_eq (c : L →+* L) (m : ℕ) : KPW L c m = PW L c m ⊓ IntGL L m := by sorry
