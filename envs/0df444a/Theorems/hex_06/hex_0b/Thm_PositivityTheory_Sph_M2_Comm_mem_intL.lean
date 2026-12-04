-- Prove2me | Theorems.hex_06.hex_0b.Thm_PositivityTheory_Sph_M2_Comm_mem_intL
-- name    : PositivityTheory.Sph.M2.Comm.mem_intL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:16:32.561026+00:00
-- url     : https://prove2.me/theorems/060b8741-a26c-576e-95b6-13ee487fb762
-- title:
--   Comm: mem int L
-- statement:
--   The Comm construction uses the mem int L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemRangeOfEntries.lean#L141-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemRangeOfEntries.lean#L141-L141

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

theorem PositivityTheory.Sph.M2.Comm.mem_intL (x : L) : x ∈ intL L ↔ Valued.v x ≤ (1 : WithZero (Multiplicative ℤ)) := by sorry
