-- Prove2me | Theorems.hex_1e.hex_3e.Thm_PI_SRW_cstab_inv
-- name    : PI.SRW.cstab_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:48:28.029456+00:00
-- url     : https://prove2.me/theorems/1e3e6db7-97d1-53b1-b190-2928de2ad65c
-- title:
--   SRW: cstab inv
-- statement:
--   The SRW construction uses the cstab inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/AdjointActionReduction.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/AdjointActionReduction.lean#L35-L44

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

theorem PI.SRW.cstab_inv {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (hI : CStab I) : CStab I⁻¹ := by sorry
