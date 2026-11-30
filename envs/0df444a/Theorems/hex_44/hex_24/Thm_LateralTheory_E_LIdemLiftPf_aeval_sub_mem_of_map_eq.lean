-- Prove2me | Theorems.hex_44.hex_24.Thm_LateralTheory_E_LIdemLiftPf_aeval_sub_mem_of_map_eq
-- name    : LateralTheory.E.LIdemLiftPf.aeval_sub_mem_of_map_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:27:32.851082+00:00
-- url     : https://prove2.me/theorems/4424edd7-2a47-4f4e-82ed-536565d2e66b
-- title:
--   LIdem Lift Pf: aeval sub mem of map eq
-- statement:
--   The LIdem Lift Pf construction uses the aeval sub mem of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemLiftPf.lean#L114-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemLiftPf.lean#L114-L124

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

theorem LateralTheory.E.LIdemLiftPf.aeval_sub_mem_of_map_eq {A : Type} [CommRing A] (I : Ideal A) {B : Type} [CommRing B] [Algebra A B]
    (f f' : A[X]) (h : f.map (Ideal.Quotient.mk I) = f'.map (Ideal.Quotient.mk I)) (b : B) :
    aeval b f - aeval b f' ∈ I.map (algebraMap A B) := by sorry
