-- Prove2me | Theorems.hex_26.hex_88.Thm_P2M_PIW_AdelClassFin_hform_add_left__8d9208e82c86
-- name    : P2M_PIW_AdelClassFin_hform_add_left__8d9208e82c86
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:28:22.094231+00:00
-- url     : https://prove2.me/theorems/268843d6-62e5-42d1-81c5-6937dfc5ffff
-- title:
--   P2 M PIW Adel Class Fin hform add left  8d9208e82c86: P2 M PIW Adel Class Fin hform add left  8d9208e82c86
-- statement:
--   The P2 M PIW Adel Class Fin hform add left  8d9208e82c86 construction uses the P2 M PIW Adel Class Fin hform add left  8d9208e82c86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/HformSmulRight.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicClassFiniteness/HformSmulRight.lean#L16-L18

import Mathlib
import Definitions.hex_15.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HformSelfStar
import Definitions.hex_3f.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_IdealMulPrincipal
import Definitions.hex_66.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HformSmulRight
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
open Formalism.UG NumberField
open scoped Matrix
variable {E : Type} [Field E] [StarRing E] {m : ℕ} (J : Matrix (Fin m) (Fin m) E)

theorem P2M_PIW_AdelClassFin_hform_add_left__8d9208e82c86 (x x' y : Fin m → E) :
    hform (starRingEnd E) J (x + x') y = hform (starRingEnd E) J x y + hform (starRingEnd E) J x' y := by sorry

alias «PIW».«AdelClassFin».«hform_add_left'» := P2M_PIW_AdelClassFin_hform_add_left__8d9208e82c86
