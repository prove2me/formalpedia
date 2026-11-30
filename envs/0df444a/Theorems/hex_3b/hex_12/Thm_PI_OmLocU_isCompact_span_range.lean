-- Prove2me | Theorems.hex_3b.hex_12.Thm_PI_OmLocU_isCompact_span_range
-- name    : PI.OmLocU.isCompact_span_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:47:04.692033+00:00
-- url     : https://prove2.me/theorems/3b12cb1a-6891-506e-82da-533f2cfbaaaf
-- title:
--   Om Loc U: is Compact span range
-- statement:
--   The Om Loc U construction uses the is Compact span range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/IsCompactSpanRange.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/IsCompactSpanRange.lean#L16-L32

import Mathlib
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Definitions.hex_c1.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementA
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem PI.OmLocU.isCompact_span_range {ι M : Type} [Fintype ι] [AddCommGroup M] [Module (Fv F v) M]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul (Fv F v) M] (w : ι → M) :
    IsCompact ((Submodule.span (v.adicCompletionIntegers F) (Set.range w) :
      Submodule (v.adicCompletionIntegers F) M) : Set M) := by sorry
