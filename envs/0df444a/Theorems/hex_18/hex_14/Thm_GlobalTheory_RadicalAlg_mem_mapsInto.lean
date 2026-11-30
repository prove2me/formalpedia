-- Prove2me | Theorems.hex_18.hex_14.Thm_GlobalTheory_RadicalAlg_mem_mapsInto
-- name    : GlobalTheory.RadicalAlg.mem_mapsInto
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:51:56.006366+00:00
-- url     : https://prove2.me/theorems/1814663d-fd16-42c3-b57b-48fc8d8280e5
-- title:
--   Radical Alg: mem maps Into
-- statement:
--   The Radical Alg construction uses the mem maps Into property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L22-L23

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
omit [FiniteDimensional K V]

theorem GlobalTheory.RadicalAlg.mem_mapsInto {U T : Submodule K V} {X : V →ₗ[K] V} :
    X ∈ mapsInto U T ↔ ∀ y ∈ U, X y ∈ T := by sorry
