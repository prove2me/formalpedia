-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryRep.dist_integrated_ccToL1_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:08:11.81217+00:00
-- url     : https://prove2.me/submissions/20a95bd1-286f-4d8b-a20a-85e748f436ab

import Mathlib
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_d0.hex_8d.Thm_GroundTheory_Automorphic_UnitaryRep_norm_integrated_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace GroundTheory.Automorphic.UnitaryRep
theorem _root_.solution (π : UnitaryRep G H) (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] (f f' : CompactlySupportedContinuousMap G ℂ) :
    dist (π.integrated ν (UnitaryRep.ccToL1 ν f)) (π.integrated ν (UnitaryRep.ccToL1 ν f')) ≤
      ∫ x, ‖f x - f' x‖ ∂ν := by
  have hf := f.continuous.memLp_of_hasCompactSupport (μ := ν) (p := 1) f.hasCompactSupport
  have hf' := f'.continuous.memLp_of_hasCompactSupport (μ := ν) (p := 1) f'.hasCompactSupport
  have h1 : UnitaryRep.ccToL1 ν f - UnitaryRep.ccToL1 ν f' = (hf.sub hf').toLp (⇑f - ⇑f') :=
    (MemLp.toLp_sub hf hf').symm
  have h2 : ‖UnitaryRep.ccToL1 ν f - UnitaryRep.ccToL1 ν f'‖ = ∫ x, ‖f x - f' x‖ ∂ν := by
    rw [h1, L1.norm_eq_integral_norm]
    exact integral_congr_ae ((hf.sub hf').coeFn_toLp.mono fun x hx => congrArg norm hx)
  calc dist (π.integrated ν (UnitaryRep.ccToL1 ν f)) (π.integrated ν (UnitaryRep.ccToL1 ν f'))
      = ‖π.integrated ν (UnitaryRep.ccToL1 ν f) - π.integrated ν (UnitaryRep.ccToL1 ν f')‖ :=
        dist_eq_norm _ _
    _ = ‖π.integrated ν (UnitaryRep.ccToL1 ν f - UnitaryRep.ccToL1 ν f')‖ := by
        rw [ContinuousLinearMap.map_sub]
    _ ≤ ‖UnitaryRep.ccToL1 ν f - UnitaryRep.ccToL1 ν f'‖ := π.norm_integrated_le ν _
    _ = ∫ x, ‖f x - f' x‖ ∂ν := h2
end GroundTheory.Automorphic.UnitaryRep
