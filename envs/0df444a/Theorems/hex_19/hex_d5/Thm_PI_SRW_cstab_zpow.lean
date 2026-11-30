-- Prove2me | Theorems.hex_19.hex_d5.Thm_PI_SRW_cstab_zpow
-- name    : PI.SRW.cstab_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:48:26.686463+00:00
-- url     : https://prove2.me/theorems/19d5b793-f9c0-5fc1-8071-c8fbf44c5ff2
-- title:
--   SRW: cstab zpow
-- statement:
--   The SRW construction uses the cstab zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/AdjointActionReduction.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/AdjointActionReduction.lean#L54-L62

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_bf.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTraceSurjective_IsTrMulConjOfMem
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
open PI PI.SRW
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.SRW.cstab_zpow {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (hI : CStab I) (n : ℤ) :
    CStab (I ^ n) := by sorry
