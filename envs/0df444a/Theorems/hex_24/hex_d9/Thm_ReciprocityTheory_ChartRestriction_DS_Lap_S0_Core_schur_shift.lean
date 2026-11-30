-- Prove2me | Theorems.hex_24.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_schur_shift
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.schur_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:41:27.365518+00:00
-- url     : https://prove2.me/theorems/24d9131b-ff53-5b0c-b018-333ffc314e68
-- title:
--   Core: schur shift
-- statement:
--   The Core construction uses the schur shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/HpkMulVecMulVec.lean#L134-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/HpkMulVecMulVec.lean#L134-L179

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.schur_shift (k r : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat k r → (H →L[ℂ] H)) (w : H) (d : ℝ) (μG : Measure (Mt k r))
    (hσ : Formalism.MainNotions.S.IsURepOn (UH (Hpk k r)) σ) (hw : ‖w‖ = 1) (hF : IsFdegB μG σ d)
    (hG : Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG) (y : Mat k r) (hy : y ∈ UH (Hpk k r)) :
    Integrable (fun g : Mt k r => Formalism.MainNotions.S.eFun μG σ w (Matrix.of g) * ⟪w, σ (y * Matrix.of g) w⟫_ℂ) μG ∧
      ∫ g : Mt k r, Formalism.MainNotions.S.eFun μG σ w (Matrix.of g) * ⟪w, σ (y * Matrix.of g) w⟫_ℂ ∂μG = ⟪w, σ y w⟫_ℂ := by sorry
