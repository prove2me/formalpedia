-- Prove2me | Theorems.hex_2b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_orthAntiQ
-- name    : PI.UnitaryGroupMassFormula.ScalEquivGen.orthAntiQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:21:07.038121+00:00
-- url     : https://prove2.me/theorems/2b6a05a8-c8e8-4bfd-93be-4301a0bfd636
-- title:
--   Scal Equiv Gen: orth Anti Q
-- statement:
--   The Scal Equiv Gen construction uses the orth Anti Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L20-L23

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.UnitaryGroupMassFormula.ScalEquivGen.orthAntiQ {U U' : Submodule E S.V} (h : U ≤ U') : orth S U' ≤ orth S U := by sorry
