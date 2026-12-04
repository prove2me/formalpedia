-- Prove2me | Theorems.hex_1a.hex_0b.Thm_GlobalTheory_TrDualExpand_sum_range_even
-- name    : GlobalTheory.TrDualExpand.sum_range_even
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:02:47.247611+00:00
-- url     : https://prove2.me/theorems/1a0b2a7d-59fa-5545-aba7-2635daefeec2
-- title:
--   Tr Dual Expand: sum range even
-- statement:
--   The Tr Dual Expand construction uses the sum range even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceDualExpansionOrbitLength.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceDualExpansionOrbitLength.lean#L25-L31

import Mathlib
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceDualExpansionOrbitLength
import Theorems.hex_58.hex_12.Thm_Formalism_L2_Th1_D_TraceDualSums_sum_range_even

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.TrDualExpand
variable {K : Type} [Field K]

theorem GlobalTheory.TrDualExpand.sum_range_even (m : ℕ) (G : ℕ → K) :
    ∑ n ∈ Finset.range (2 * m), (if n % 2 = 0 then G n else 0) = ∑ i ∈ Finset.range m, G (2 * i) := by sorry
