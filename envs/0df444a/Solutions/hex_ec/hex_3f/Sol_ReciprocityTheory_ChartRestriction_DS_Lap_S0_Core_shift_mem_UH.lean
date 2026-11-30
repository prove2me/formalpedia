-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.shift_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:03.03167+00:00
-- url     : https://prove2.me/submissions/98f566e9-1635-46b9-9c6f-a7ec0067c920

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_99.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntegralNormSqCoef
import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Theorems.hex_2a.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_mul_mem_UH
import Theorems.hex_e8.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_inv_mem_UH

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
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
theorem _root_.solution (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (x₀ h m x : Mat k r)
    (hx₀ : x₀ ∈ UH (Hpk k r)) (hh : h ∈ UWset k r z) (hm : m ∈ Nset k r) (hx : x ∈ UH (Hpk k r)) :
    x₀⁻¹ * (h * m * x) ∈ UH (Hpk k r) :=
  mul_mem_UH k r (inv_mem_UH k r x₀ hx₀) (mul_mem_UH k r (mul_mem_UH k r hh.1 hm.1) hx)
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
