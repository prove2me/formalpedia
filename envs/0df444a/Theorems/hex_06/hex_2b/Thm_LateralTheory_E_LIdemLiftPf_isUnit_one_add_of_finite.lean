-- Prove2me | Theorems.hex_06.hex_2b.Thm_LateralTheory_E_LIdemLiftPf_isUnit_one_add_of_finite
-- name    : LateralTheory.E.LIdemLiftPf.isUnit_one_add_of_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:12.403725+00:00
-- url     : https://prove2.me/theorems/062b933b-022e-5bf1-b922-c96b5a0fc4f4
-- title:
--   LIdem Lift Pf: is Unit one add of finite
-- statement:
--   The LIdem Lift Pf construction uses the is Unit one add of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemLiftPf.lean#L126-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemLiftPf.lean#L126-L139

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

theorem LateralTheory.E.LIdemLiftPf.isUnit_one_add_of_finite {A : Type} [CommRing A] (I : Ideal A) (hI : I ≤ Ideal.jacobson ⊥)
    {B : Type} [CommRing B] [Algebra A B] [Module.Finite A B] (s : B)
    (hs : s - 1 ∈ I.map (algebraMap A B)) : IsUnit s := by sorry
