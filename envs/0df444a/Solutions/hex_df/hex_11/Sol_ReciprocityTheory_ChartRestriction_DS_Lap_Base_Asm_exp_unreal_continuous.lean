-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm.exp_unreal_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:56:30.803152+00:00
-- url     : https://prove2.me/submissions/deedb97d-abc3-40d9-ac64-f55e7770c47d

import Definitions.hex_5d.hex_ce.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_AssemblyStatement
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_15.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HWExists
import Definitions.hex_53.hex_8a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_Assembly
import Theorems.hex_92.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_exp_mat_continuous
import Theorems.hex_e0.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_unreal_continuous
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
theorem _root_.solution :
    Continuous fun x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r) =>
      (NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _)) : Mat k r) :=
  exp_mat_continuous.comp unreal_continuous
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.Asm
