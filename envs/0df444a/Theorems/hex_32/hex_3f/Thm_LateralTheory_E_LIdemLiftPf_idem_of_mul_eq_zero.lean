-- Prove2me | Theorems.hex_32.hex_3f.Thm_LateralTheory_E_LIdemLiftPf_idem_of_mul_eq_zero
-- name    : LateralTheory.E.LIdemLiftPf.idem_of_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:20.10527+00:00
-- url     : https://prove2.me/theorems/323f45ee-df2b-5c50-805a-b09137b59ddc
-- title:
--   LIdem Lift Pf: idem of mul eq zero
-- statement:
--   The LIdem Lift Pf construction uses the idem of mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemLiftPf.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemLiftPf.lean#L27-L34

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Definitions.hex_30.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_LIdemLiftPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LIdemLiftPf
open Polynomial

theorem LateralTheory.E.LIdemLiftPf.idem_of_mul_eq_zero {B : Type} [CommRing B] (x y : B) (hxy : x * y = 0) (hu : IsUnit (x + y)) :
    IsIdempotentElem (x * hu.unit⁻¹) := by sorry
