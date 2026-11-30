-- Prove2me | Theorems.hex_13.hex_55.Thm_GlobalTheory_NormSign_sigmaOf_aE
-- name    : GlobalTheory.NormSign.sigmaOf_aE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:07:32.627576+00:00
-- url     : https://prove2.me/theorems/13552f36-6251-54d7-8a29-48e19d53e3d2
-- title:
--   Norm Sign: sigma Of a E
-- statement:
--   The Norm Sign construction uses the sigma Of a E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L209-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L209-L214

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem GlobalTheory.NormSign.sigmaOf_aE {R : Ranks} (H : Host R) (g : R.GG) :
    H.sigmaOf g (H.sqq) = ((g.1.1 : ℤ) : H.E) * H.sqq := by sorry
