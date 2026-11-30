-- Prove2me | Theorems.hex_1f.hex_cf.Thm_PI_UnitaryGroupMassFormula_LCG_ap_inUJ
-- name    : PI.UnitaryGroupMassFormula.LCG.ap_inUJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:39:33.331252+00:00
-- url     : https://prove2.me/theorems/1fcff574-5b8f-4d6e-b9eb-a53302e75aff
-- title:
--   LCG: ap in UJ
-- statement:
--   The LCG construction uses the ap in UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeCountingBound/ArchPlace.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeCountingBound/ArchPlace.lean#L60-L65

import Mathlib
import Definitions.hex_02.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_SepDefs
import Definitions.hex_b4.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeSizeContinuity_GramLowOf
import Definitions.hex_78.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeCountingBound_ArchPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LCG

theorem PI.UnitaryGroupMassFormula.LCG.ap_inUJ {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) :
    (Formalism.MainNotions.S.uMat g)ᴴ * Formalism.REAL.Jm ε * Formalism.MainNotions.S.uMat g = Formalism.REAL.Jm ε := by sorry
