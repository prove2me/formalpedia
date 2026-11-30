-- Prove2me | Theorems.hex_0a.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_coef_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.coef_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:40:21.56291+00:00
-- url     : https://prove2.me/theorems/0a81333d-3e8a-59a2-a7eb-6a15dfb5d696
-- title:
--   Core: coef mul
-- statement:
--   The Core construction uses the coef mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/HpkMulVecMulVec.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/HpkMulVecMulVec.lean#L118-L132

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_99.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntegralNormSqCoef
import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.coef_mul (k r : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat k r → (H →L[ℂ] H)) (w : H) (hσ : Formalism.MainNotions.S.IsURepOn (UH (Hpk k r)) σ)
    (y g : Mat k r) (hy : y ∈ UH (Hpk k r)) (hg : g ∈ UH (Hpk k r)) :
    ⟪w, σ (y * g) w⟫_ℂ = ⟪σ y⁻¹ w, σ g w⟫_ℂ := by sorry
