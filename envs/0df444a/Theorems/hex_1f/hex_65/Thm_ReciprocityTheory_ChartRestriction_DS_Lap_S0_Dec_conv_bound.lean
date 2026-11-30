-- Prove2me | Theorems.hex_1f.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_conv_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.conv_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:41:33.046447+00:00
-- url     : https://prove2.me/theorems/1f65b570-1e3a-5961-9fe5-7fc4cc6e34b2
-- title:
--   Dec: conv bound
-- statement:
--   The Dec construction uses the conv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/ProductBoundOfFactorBounds.lean#L58-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/ProductBoundOfFactorBounds.lean#L58-L93

import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.conv_bound (k r : ℕ) (μG : Measure (Mt k r)) (hG : Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG)
    (a : ℝ) (ha : 0 ≤ a)
    (hI : Integrable (fun g : Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of g) ^ (-(a / 2))) μG)
    (y : Mat k r) (hy : y ∈ UH (Hpk k r)) :
    ∫⁻ g : Mt k r, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of g) ^ (-a) * Formalism.FourierDecayAlt.B.gN (y * Matrix.of g) ^ (-a)) ∂μG ≤
      ENNReal.ofReal (2 * (∫ g : Mt k r, Formalism.FourierDecayAlt.B.gN (Matrix.of g) ^ (-(a / 2)) ∂μG) *
        Formalism.FourierDecayAlt.B.gN y ^ (-(a / 4))) := by sorry
