-- Prove2me | Theorems.hex_14.hex_1d.Thm_LateralTheory_DivDb_ExpVanPf_deriv_E
-- name    : LateralTheory.DivDb.ExpVanPf.deriv_E
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:31.717134+00:00
-- url     : https://prove2.me/theorems/141db239-bc9f-5c14-9562-fa224477aef6
-- title:
--   Exp Van Pf: deriv E
-- statement:
--   The Exp Van Pf construction uses the deriv E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ExpVanPf.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ExpVanPf.lean#L14-L26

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

theorem LateralTheory.DivDb.ExpVanPf.deriv_E (Y : Mat C N) (p : Fin N × Fin N) :
    PowerSeries.derivative C (E Y p) = MvPolynomial.aeval (E Y) (DX Y (MvPolynomial.X p)) := by sorry
