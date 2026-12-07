-- Prove2me | Theorems.hex_17.hex_56.Thm_GlobalTheory_FullRankCoinv_LeftScale_exists_eq_mul_matInt_orbO
-- name    : GlobalTheory.FullRankCoinv.LeftScale.exists_eq_mul_matInt_orbO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:49:01.175181+00:00
-- url     : https://prove2.me/theorems/17564e5b-301f-5046-8f3c-a7f2a7e2b2d8
-- title:
--   Left Scale: exists eq mul mat Int orb O
-- statement:
--   The Left Scale construction uses the exists eq mul mat Int orb O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqMulMatIntOrbO.lean#L87-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqMulMatIntOrbO.lean#L87-L143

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
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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

theorem GlobalTheory.FullRankCoinv.LeftScale.exists_eq_mul_matInt_orbO : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k]
    [BorelSpace k] (ν : MeasureTheory.Measure k) [ν.IsAddHaarMeasure] (n d : ℕ),
    IsClopen (GlobalTheory.FullRankCoinv.LeftScale.orbO k n d) → IsCompact (GlobalTheory.FullRankCoinv.LeftScale.orbO k n d) →
    (∀ Y ∈ GlobalTheory.FullRankCoinv.LeftScale.orbO k n d, Y.rank = n) →
    ∀ Λ : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ,
      (∀ κ ∈ GlobalTheory.SplitWeil.KO k (Fin d), ∀ φ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, Λ (fun Y => φ (Y * κ.val)) = Λ φ) →
      ∃ C : ℂ, ∀ φ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, (∀ Y, φ Y ≠ 0 → Y ∈ GlobalTheory.FullRankCoinv.LeftScale.orbO k n d) →
        Λ φ = C * GlobalTheory.FullRankCoinv.LeftScale.matInt ν φ := by sorry
