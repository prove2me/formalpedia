-- Prove2me | Theorems.hex_12.hex_8c.Thm_GlobalTheory_FullRankCoinv_LeftScale_exists_sum_pieces
-- name    : GlobalTheory.FullRankCoinv.LeftScale.exists_sum_pieces
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:49:03.201291+00:00
-- url     : https://prove2.me/theorems/128c08c8-c5bd-537f-a708-dc156de5be66
-- title:
--   Left Scale: exists sum pieces
-- statement:
--   The Left Scale construction uses the exists sum pieces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqMulMatIntOrbO.lean#L145-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqMulMatIntOrbO.lean#L145-L195

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_ed.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatIntIndicatorNeZero
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbit
import Definitions.hex_b0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbit
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_9a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqMulMatIntOrbO
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.LeftScale

theorem GlobalTheory.FullRankCoinv.LeftScale.exists_sum_pieces : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ), n < d →
    IsClopen (GlobalTheory.FullRankCoinv.LeftScale.orbO k n d) →
    ∀ φ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∃ (s : Finset (GL (Fin d) k))
      (ψ : GL (Fin d) k → Matrix (Fin n) (Fin d) k → ℂ), φ = ∑ h ∈ s, ψ h ∧
        ∀ h ∈ s, ψ h ∈ GlobalTheory.FullRankCoinv.fullRk k n d ∧
          ∀ Y, ψ h (Y * h.val) ≠ 0 → Y ∈ GlobalTheory.FullRankCoinv.LeftScale.orbO k n d := by sorry
