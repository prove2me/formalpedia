-- Prove2me | Theorems.hex_36.hex_9d.Thm_GlobalTheory_CobEdges_killCompl_thirdBlock_threeGroupsThirdVariables
-- name    : GlobalTheory.CobEdges.killCompl_thirdBlock_threeGroupsThirdVariables
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:07:01.999982+00:00
-- url     : https://prove2.me/theorems/369d2679-195b-594f-81be-6c6d2fc1d420
-- title:
--   Cob Edges: kill Compl third Block three Groups Third Variables
-- statement:
--   The Cob Edges construction uses the kill Compl third Block three Groups Third Variables property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L217-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal.lean#L217-L218

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {Q : Type} [CommRing Q] {d : ℕ}

theorem GlobalTheory.CobEdges.killCompl_thirdBlock_threeGroupsThirdVariables : (fun i => killCompl (e3 d) (x3 (R := Q) (d := d) i)) = fun i => X i := by sorry
