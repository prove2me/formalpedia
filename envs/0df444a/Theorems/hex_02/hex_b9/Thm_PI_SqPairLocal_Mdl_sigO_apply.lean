-- Prove2me | Theorems.hex_02.hex_b9.Thm_PI_SqPairLocal_Mdl_sigO_apply
-- name    : PI.SqPairLocal.Mdl.sigO_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:53:58.968388+00:00
-- url     : https://prove2.me/theorems/02b93b7f-eb8d-4a8d-b606-580f2e1b0486
-- title:
--   Mdl: sig O apply
-- statement:
--   The Mdl construction uses the sig O apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/DetectIdeal.lean#L67-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/DetectIdeal.lean#L67-L67

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing Topology Filter
open PI PI.SqPairLocal PI.SqPairLocal.Mdl
open PI.SqPairLocal Formalism.BasicNotions.Examples₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] (v : HeightOneSpectrum (𝓞 E))
variable (hv : v.asIdeal.comap (cj E) = v.asIdeal)

theorem PI.SqPairLocal.Mdl.sigO_apply (x : v.adicCompletionIntegers E) : sigO v hv x = sigR v hv x := by sorry
