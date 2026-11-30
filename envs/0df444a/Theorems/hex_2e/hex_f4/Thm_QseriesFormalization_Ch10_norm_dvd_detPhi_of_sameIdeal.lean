-- Prove2me | Theorems.hex_2e.hex_f4.Thm_QseriesFormalization_Ch10_norm_dvd_detPhi_of_sameIdeal
-- name    : QseriesFormalization.Ch10.norm_dvd_detPhi_of_sameIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:18:02.515805+00:00
-- url     : https://prove2.me/theorems/2ef44359-04f2-5f33-8009-5f9051fbec6a
-- title:
--   Ch10: norm dvd det Phi of same Ideal
-- statement:
--   The Ch10 construction uses the norm dvd det Phi of same Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L27-L39
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L27-L39

import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Mathlib.Tactic
import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.norm_dvd_detPhi_of_sameIdeal {x y : PhiInt}
    (h : sameIdeal x y) :
    PhiInt.norm x ∣ detPhi x y := by sorry
