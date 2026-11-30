-- Prove2me | Theorems.hex_3a.hex_86.Thm_GlobalTheory_KroneckerCongruence_map_liftV
-- name    : GlobalTheory.KroneckerCongruence.map_liftV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:25:52.229508+00:00
-- url     : https://prove2.me/theorems/3a863da6-753f-4397-8a3a-e09a7d875796
-- title:
--   Kronecker Congruence: map lift V
-- statement:
--   The Kronecker Congruence construction uses the map lift V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L155-L156

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)

theorem GlobalTheory.KroneckerCongruence.map_liftV (x : HahnSeries ℚ Ω) (h : ∀ r, x.coeff r ∈ V) : hahnSeriesCoeffRingHomMap V.subtype (liftV V x h) = x := by sorry
