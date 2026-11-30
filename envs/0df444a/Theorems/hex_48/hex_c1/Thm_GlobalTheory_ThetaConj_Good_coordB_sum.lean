-- Prove2me | Theorems.hex_48.hex_c1.Thm_GlobalTheory_ThetaConj_Good_coordB_sum
-- name    : GlobalTheory.ThetaConj.Good.coordB_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:44:19.588976+00:00
-- url     : https://prove2.me/theorems/48c1244c-6f1c-4adb-8011-d9f383fdafc9
-- title:
--   Good: coord B sum
-- statement:
--   The Good construction uses the coord B sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTraceCompatibleTorusEmbeddingStandardTorus.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTraceCompatibleTorusEmbeddingStandardTorus.lean#L172-L180

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj

theorem GlobalTheory.ThetaConj.Good.coordB_sum {D : D7} {T : Tor D} (h : Good D T) {N N' r : ℕ}
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} (hb : TaylorLogMetric.Orthonormal D b) (c : Fin r → ℂ) (j : Fin r) :
    coordB D T b j (∑ i, c i • embV D T (b i)) = c j := by sorry
