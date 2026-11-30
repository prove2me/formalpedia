-- Prove2me | Theorems.hex_3c.hex_08.Thm_LateralTheory_KummerTheory_AW_isZero_pos
-- name    : LateralTheory.KummerTheory.AW.isZero_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:15:50.40536+00:00
-- url     : https://prove2.me/theorems/3c081d89-397e-5987-b113-effb5eceacf8
-- title:
--   AW: is Zero pos
-- statement:
--   The AW construction uses the is Zero pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L67-L70

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}

theorem LateralTheory.KummerTheory.AW.isZero_pos (E : Spc) (i : ℤ) (hi : 0 < i) : IsZero (((chains R).obj E).X i) := by sorry
