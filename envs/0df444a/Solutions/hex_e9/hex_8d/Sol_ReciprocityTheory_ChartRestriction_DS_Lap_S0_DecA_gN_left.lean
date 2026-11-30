-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.gN_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:23:05.944646+00:00
-- url     : https://prove2.me/submissions/4f2cff16-a0ee-4ad8-b9ec-1dbb71dd7ea8

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Theorems.hex_59.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
theorem _root_.solution {k r : ℕ} {κ : Mat k r} (g : Mat k r) (hκ : κᴴ * κ = 1) :
    Formalism.FourierDecayAlt.B.gN (κ * g) = Formalism.FourierDecayAlt.B.gN g := by
  unfold Formalism.FourierDecayAlt.B.gN
  rw [gN_sq, gN_sq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc κᴴ, hκ, Matrix.one_mul]
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
