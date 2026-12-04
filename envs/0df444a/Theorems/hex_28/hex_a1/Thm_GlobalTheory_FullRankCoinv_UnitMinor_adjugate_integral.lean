-- Prove2me | Theorems.hex_28.hex_a1.Thm_GlobalTheory_FullRankCoinv_UnitMinor_adjugate_integral
-- name    : GlobalTheory.FullRankCoinv.UnitMinor.adjugate_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:16:36.724932+00:00
-- url     : https://prove2.me/theorems/28a1475e-5581-59b1-b1a8-64c4fd2a2cf3
-- title:
--   Unit Minor: adjugate integral
-- statement:
--   The Unit Minor construction uses the adjugate integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGroupOfUnitMinorStable.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGroupOfUnitMinorStable.lean#L15-L21

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGroupOfUnitMinorStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.UnitMinor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.UnitMinor.adjugate_integral {n : ℕ} (X : Matrix (Fin n) (Fin n) k) (hX : ∀ i j, X i j ∈ 𝒪[k]) :
    ∀ i j, X.adjugate i j ∈ 𝒪[k] := by sorry
