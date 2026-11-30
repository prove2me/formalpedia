-- Prove2me | Theorems.hex_13.hex_62.Thm_PIW_AdelClassFin_cT_mulVec_apply
-- name    : PIW.AdelClassFin.cT_mulVec_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T13:29:37.412531+00:00
-- url     : https://prove2.me/theorems/13622202-0ede-4f02-9879-4e8b6a80d4d8
-- title:
--   Adel Class Fin: c T mul Vec apply
-- statement:
--   The Adel Class Fin construction uses the c T mul Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/HformSingleLeft.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/HformSingleLeft.lean#L53-L56

import Mathlib
import Definitions.hex_15.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HformSelfStar
import Definitions.hex_a9.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HformSingleLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.AdelClassFin
open Formalism.UG
open scoped Matrix
variable {E : Type} [Field E] [StarRing E]

theorem PIW.AdelClassFin.cT_mulVec_apply {n k : Type} [Fintype n] (J : Matrix n n E) (V : Matrix n k E) (z : n → E) (i : k) :
    ((cT (starRingEnd E) V * J) *ᵥ z) i = hform (starRingEnd E) J (fun r => V r i) z := by sorry
