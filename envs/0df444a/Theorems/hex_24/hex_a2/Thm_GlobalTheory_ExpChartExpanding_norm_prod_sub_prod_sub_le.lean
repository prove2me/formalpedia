-- Prove2me | Theorems.hex_24.hex_a2.Thm_GlobalTheory_ExpChartExpanding_norm_prod_sub_prod_sub_le
-- name    : GlobalTheory.ExpChartExpanding.norm_prod_sub_prod_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:18:55.835649+00:00
-- url     : https://prove2.me/theorems/24a27278-e2e7-4093-a4e1-96a94728cd6d
-- title:
--   Exp Chart Expanding: norm prod sub prod sub le
-- statement:
--   The Exp Chart Expanding construction uses the norm prod sub prod sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L95-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrderedProductExpExpandingRealSmul.lean#L95-L144

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.ExpChartExpanding
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem GlobalTheory.ExpChartExpanding.norm_prod_sub_prod_sub_le {s : ℝ} : ∀ (m : ℕ) (E : Fin m → A) (t t' : Fin m → ℝ),
    (∀ i, ‖E i‖ ≤ 1) → (∀ i, t i ∈ Set.Icc 0 s) → (∀ i, t' i ∈ Set.Icc 0 s) →
    ‖(List.ofFn fun i => NormedSpace.exp (t i • E i)).prod -
      (List.ofFn fun i => NormedSpace.exp (t' i • E i)).prod - ∑ i, (t i - t' i) • E i‖ ≤
      (∑ i, |t i - t' i|) * (Real.exp (m * s) - 1)
  := by sorry
