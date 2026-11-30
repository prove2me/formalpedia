-- Prove2me | Theorems.hex_17.hex_f4.Thm_PI_LocDualGen_Part2_dualAtL_mul_unit
-- name    : PI.LocDualGen.Part2.dualAtL_mul_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:35:01.788889+00:00
-- url     : https://prove2.me/theorems/17f44af4-414e-4391-a909-3195b128ed19
-- title:
--   Part2: dual At L mul unit
-- statement:
--   The Part2 construction uses the dual At L mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDualGenerator/DualAtLMulUnit.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDualGenerator/DualAtLMulUnit.lean#L18-L39

import Mathlib
import Definitions.hex_0e.hex_74.Def_Formalism_PeriodIntegrals_LocDualGen
import Definitions.hex_5f.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_DualAtLMulUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc
open PI PI.LocDualGen PI.LocDualGen.Part2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)

theorem PI.LocDualGen.Part2.dualAtL_mul_unit (δ : A.Fp) (u : 𝒪[A.Fp]) (hu : IsUnit u) (h : DualAtL A δ) :
    DualAtL A (δ * (u : A.Fp)) := by sorry
