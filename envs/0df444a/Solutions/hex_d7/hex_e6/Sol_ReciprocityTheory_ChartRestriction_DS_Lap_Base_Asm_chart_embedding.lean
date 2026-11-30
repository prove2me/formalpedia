-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm.chart_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:59:25.349217+00:00
-- url     : https://prove2.me/submissions/381c3d8e-04b9-4e7a-8a14-8074f2ca41f8

import Definitions.hex_5d.hex_ce.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_AssemblyStatement
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_15.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HWExists
import Definitions.hex_53.hex_8a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_Assembly
import Theorems.hex_df.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_exp_unreal_continuous
import Theorems.hex_22.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm
theorem _root_.solution
    (hinj : ∀ Y ∈ Formalism.MainNotions.S.lieOf (Formalism.QuantumDeterminants.Nset k r), ∀ Y' ∈ Formalism.MainNotions.S.lieOf (Formalism.QuantumDeterminants.Nset k r),
      NormedSpace.exp Y = NormedSpace.exp Y' → Y = Y')
    (hunr : ∀ x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r),
      Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _) ∈ Formalism.MainNotions.S.lieOf (Formalism.QuantumDeterminants.Nset k r)) :
    MeasurableEmbedding (chart k r) := by
  have hcont : Continuous (chart k r) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp exp_unreal_continuous)
  refine hcont.measurableEmbedding ?_
  intro x y hxy
  have h1 : NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))) =
      NormedSpace.exp (Formalism.MainNotions.S.unrealify (y : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))) := by
    ext i j
    exact congrFun (congrFun hxy i) j
  have h2 := hinj _ (hunr x) _ (hunr y) h1
  exact Subtype.ext ((unrealL (2 * r + k + 1)).injective h2)
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm
