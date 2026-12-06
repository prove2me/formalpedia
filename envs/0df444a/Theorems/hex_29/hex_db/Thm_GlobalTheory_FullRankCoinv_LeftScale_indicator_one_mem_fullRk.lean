-- Prove2me | Theorems.hex_29.hex_db.Thm_GlobalTheory_FullRankCoinv_LeftScale_indicator_one_mem_fullRk
-- name    : GlobalTheory.FullRankCoinv.LeftScale.indicator_one_mem_fullRk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:47:53.274621+00:00
-- url     : https://prove2.me/theorems/29db2734-e6d4-5a66-ac70-b207441b82e8
-- title:
--   Left Scale: indicator one mem full Rk
-- statement:
--   The Left Scale construction uses the indicator one mem full Rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatIntIndicatorNeZero.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatIntIndicatorNeZero.lean#L19-L29

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMemSB
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_ed.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatIntIndicatorNeZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.LeftScale
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.LeftScale.indicator_one_mem_fullRk {n d : ℕ} {U : Set (Matrix (Fin n) (Fin d) k)} (hU : IsClopen U) (hc : IsCompact U)
    (hr : ∀ Y ∈ U, Y.rank = n) : U.indicator (fun _ => (1 : ℂ)) ∈ fullRk k n d := by sorry
