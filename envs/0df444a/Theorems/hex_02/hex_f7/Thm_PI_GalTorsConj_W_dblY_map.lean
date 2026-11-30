-- Prove2me | Theorems.hex_02.hex_f7.Thm_PI_GalTorsConj_W_dblY_map
-- name    : PI.GalTorsConj.W.dblY_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:57:30.817444+00:00
-- url     : https://prove2.me/theorems/02f792cc-516f-4c1d-9552-7d96e92da3a2
-- title:
--   W: dbl Y map
-- statement:
--   The W construction uses the dbl Y map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaloisTorsionConjugacy/StAddRight.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaloisTorsionConjugacy/StAddRight.lean#L32-L34

import Mathlib
import Definitions.hex_be.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_WpBridge
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_d1.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_StAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GalTorsConj PI.GalTorsConj.W
open Formalism.L2.Th1.F
variable {K K' : Type*} [Field K] [Field K']

theorem PI.GalTorsConj.W.dblY_map (φ : K →+* K') (x y g : K) :
    φ (dblY x y g) = dblY (φ x) (φ y) (φ g) := by sorry
