-- Prove2me | Theorems.hex_2d.hex_65.Thm_GordanGenProof_zero_mem_gcone
-- name    : GordanGenProof.zero_mem_gcone
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T23:25:52.139277+00:00
-- url     : https://prove2.me/theorems/2d657940-c713-431b-b5bc-f1e58a9ff9e6
-- title:
--   Gordan Gen Proof: zero mem gcone
-- statement:
--   The Gordan Gen Proof construction uses the zero mem gcone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GordanIntegerMultiple/ExistsIntMultiple.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GordanIntegerMultiple/ExistsIntMultiple.lean#L24-L26

import Mathlib
import Definitions.hex_49.hex_1f.Def_Formalism_UnipotentAdelicQuotients_GordanCones
import Definitions.hex_f4.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GordanIntegerMultiple_ExistsIntMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GordanGenProof
open Finset

theorem GordanGenProof.zero_mem_gcone {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℚ) :
    (0 : Fin n → ℚ) ∈ gcone s f := by sorry
