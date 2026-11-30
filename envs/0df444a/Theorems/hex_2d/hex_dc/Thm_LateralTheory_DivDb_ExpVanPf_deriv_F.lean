-- Prove2me | Theorems.hex_2d.hex_dc.Thm_LateralTheory_DivDb_ExpVanPf_deriv_F
-- name    : LateralTheory.DivDb.ExpVanPf.deriv_F
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:35.495163+00:00
-- url     : https://prove2.me/theorems/2ddc10b6-b5f4-518c-9b8d-f0fdb4884502
-- title:
--   Exp Van Pf: deriv F
-- statement:
--   The Exp Van Pf construction uses the deriv F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ExpVanPf.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ExpVanPf.lean#L38-L45

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ea.hex_e2.Def_Development_EtaleCohomology_DivisorCycles_ExpVanPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ExpVanPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C] {N : ℕ}

theorem LateralTheory.DivDb.ExpVanPf.deriv_F (Y : Mat C N) (f : MP C N) :
    PowerSeries.derivative C (F Y f) = F Y (DX Y f) := by sorry
