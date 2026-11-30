-- Prove2me | Theorems.hex_03.hex_33.Thm_PI_InSClassConstW_Xflag_ge_of_inSF
-- name    : PI.InSClassConstW.Xflag_ge_of_inSF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:34.717996+00:00
-- url     : https://prove2.me/theorems/03339526-9d16-5c6e-93c5-fa7c4636bf13
-- title:
--   In SClass Const W: Xflag ge of in SF
-- statement:
--   The In SClass Const W construction uses the Xflag ge of in SF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L32-L47

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.InSClassConstW.Xflag_ge_of_inSF {T T' : E} {F : LFlag S r T} {G : LFlag S r T'} (h : InSF F G) (j : ℕ) :
    Xflag F j ≤ Xflag G j := by sorry
