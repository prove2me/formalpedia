-- Prove2me | Theorems.hex_3e.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_per_tMap_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.per_tMap_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:31:56.060342+00:00
-- url     : https://prove2.me/theorems/3ee5b646-3641-5770-990e-c9c0459dc73f
-- title:
--   Capelli Minor Restriction: per t Map single
-- statement:
--   The Capelli Minor Restriction construction uses the per t Map single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalPA.lean#L205-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalPA.lean#L205-L217

import Definitions.hex_4b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HaarRightStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
import Definitions.hex_31.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TMapSpec
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
variable {k r : ℕ}
variable {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.per_tMap_single (ε : Fin (2 * r + k + 1) → Bool) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat k r → (H →L[ℂ] H)) (z : Fin (2 * r + k + 1) → ℂ) (P : Mat k r)
    (hP : Pᴴ * Formalism.REAL.Jm ε * P = Formalism.QuantumDeterminants.Hpk k r) (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r))
    (hW : Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.UWset k r z) μW) (hN : Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN)
    (ψ : Mat k r → ℂ) (π : Mat k r → (Vp →L[ℂ] Vp)) (x₀ : Mat k r) (w : H) (d : Fin (2 * r + k + 1)) (m : H)
    (ξ : Vp) (g : Mat k r) :
    per P μW μN ψ π (tMap ε σ (xJ P z) x₀ w (Pi.single d m)) ξ g =
      cJ ε (xJ P z) (Pi.single d 1) (P * g * P⁻¹) • per P μW μN ψ π (coefX σ x₀ w m) ξ g := by sorry
