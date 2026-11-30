-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.Sset_mul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:14:28.167866+00:00
-- url     : https://prove2.me/submissions/52245f0c-9b2c-46e7-9263-129d350f3620

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
import Theorems.hex_41.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fwd_UH_mul_iff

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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
theorem _root_.solution (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (s x : Mat k r)
    (hs : s ∈ Sset k r z) : s * x ∈ UH (Hpk k r) ↔ x ∈ UH (Hpk k r) := by
  obtain ⟨h, hh, m, hm, rfl⟩ := hs
  have hsU : h * m ∈ UH (Hpk k r) := (UH_mul_iff _ h m hh.1).2 hm.1
  exact UH_mul_iff _ _ x hsU
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
