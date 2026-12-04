-- Prove2me | Theorems.hex_46.hex_68.Thm_PositivityTheory_Sph_M2_ZC_mem_int
-- name    : PositivityTheory.Sph.M2.ZC.mem_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:14:12.756+00:00
-- url     : https://prove2.me/theorems/466841e9-e854-5c12-a84e-fe62836a9af8
-- title:
--   ZC: mem int
-- statement:
--   The ZC construction uses the mem int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L29-L29

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
import Theorems.hex_7d.hex_c7.Thm_GlobalTheory_UnitarySwap_mem_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem PositivityTheory.Sph.M2.ZC.mem_int {y : L} : y ∈ intL L ↔ Valued.v y ≤ (1 : WithZero (Multiplicative ℤ)) := by sorry
