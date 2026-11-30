-- Prove2me | Theorems.hex_19.hex_c1.Thm_PI_SRW_fi_smul
-- name    : PI.SRW.fi_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:03:55.605067+00:00
-- url     : https://prove2.me/theorems/19c19297-0ac1-5a97-9ab2-fe6de9eb2e23
-- title:
--   SRW: fi smul
-- statement:
--   The SRW construction uses the fi smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/FrameReduction.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/FrameReduction.lean#L17-L18

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_57.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_RetractionReduction
import Definitions.hex_1f.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SesquilinearRepresentation
import Definitions.hex_5c.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_DualFamilyExists
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW

theorem PI.SRW.fi_smul {E : Type} [Field E] [NumberField E] {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E}
    (o : 𝓞 E) {x : E} (hx : x ∈ I) : o • x ∈ I := by sorry
