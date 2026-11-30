-- Prove2me | Theorems.hex_23.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_polar_a
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.polar_a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:34:21.547171+00:00
-- url     : https://prove2.me/theorems/23a90ba4-dbd7-5519-b165-1155071d8edb
-- title:
--   Lie Exponential Majorant: polar a
-- statement:
--   The Lie Exponential Majorant construction uses the polar a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/LieExponentialMajorantHolds.lean#L129-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/LieExponentialMajorantHolds.lean#L129-L156

import Definitions.hex_24.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqZeroOfInPOfNoncompactRankZero
import Definitions.hex_d1.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LieExponentialMajorantHolds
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.polar_a {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r} (hPP : P⁻¹ * P = 1)
    (hPP' : P * P⁻¹ = 1) {Y : Mat k r} (hY : Y ∈ Formalism.MainNotions.S.lieOf (Formalism.QuantumDeterminants.Nset k r))
    (κ : S7.KG ε) {X : Mat k r} (hX : inP ε X)
    (heq : P * NormedSpace.exp Y * P⁻¹ = S7.toMK κ * NormedSpace.exp X) :
    S7.hs (P * NormedSpace.exp Y * P⁻¹ - 1) ≤
      4 * S7.hs X * Real.exp (2 * Real.sqrt (S7.hs X)) := by sorry
