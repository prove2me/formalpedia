-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Assem.lintegral_le_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:23:22.911565+00:00
-- url     : https://prove2.me/submissions/fae02d6f-d646-4558-96c0-e13464c59334

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_c7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Assem
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
namespace PositivityTheory.KB.MomentRationality.Assem
theorem _root_.solution (μ : Measure G) [μ.IsMulLeftInvariant] (Γ : Subgroup G) [Countable Γ]
    {F T : Set G} (hF : IsFundamentalDomain Γ F μ) (f : G → ℝ≥0∞) (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (hT : ∀ x ∈ F, ∃ γ ∈ Γ, γ * x ∈ T) : ∫⁻ x in F, f x ∂μ ≤ ∫⁻ x in T, f x ∂μ := by
  have hcov : F ⊆ ⋃ g : Γ, g • T ∩ F := by
    intro x hx
    obtain ⟨γ, hγ, hxT⟩ := hT x hx
    refine Set.mem_iUnion.2 ⟨(⟨γ, hγ⟩ : Γ)⁻¹, ?_, hx⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact hxT
  calc ∫⁻ x in F, f x ∂μ ≤ ∫⁻ x in ⋃ g : Γ, g • T ∩ F, f x ∂μ := lintegral_mono_set hcov
    _ ≤ ∑' g : Γ, ∫⁻ x in g • T ∩ F, f x ∂μ := lintegral_iUnion_le _ _
    _ = ∫⁻ x in T, f x ∂μ := by
      rw [hF.setLIntegral_eq_tsum' f T]
      refine tsum_congr fun g => lintegral_congr fun x => ?_
      rw [Subgroup.smul_def]
      exact (hf _ (g⁻¹).2 x).symm
end PositivityTheory.KB.MomentRationality.Assem
