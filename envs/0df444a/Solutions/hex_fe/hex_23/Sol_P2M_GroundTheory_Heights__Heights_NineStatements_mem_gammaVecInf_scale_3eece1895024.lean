-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_mem_gammaVecInf_scale_3eece1895024
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:34:40.610481+00:00
-- url     : https://prove2.me/submissions/aa0ba509-a6c5-4449-a976-08dffed4fef3

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
import Theorems.hex_03.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_unitaryGroup_scale_04edd2e48590
import Theorems.hex_05.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_coe_realScale_830deb73bae0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (V : HermSpace E N) (n : ℕ) (hn : 0 < n)
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution (L : Submodule (𝓞 E) (Fin N → E)) (v₀ : Fin N → E) (g : RealPts V) :
    g ∈ gammaVecInf V L v₀ ↔ realScale V n hn g ∈ gammaVecInf (scaleSpace V n hn) L v₀ := by
  have hU := unitaryGroup_scale V n hn
  rw [Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    rw [Subgroup.mem_inf] at hδ
    refine ⟨⟨δ.1, by rw [hU]; exact δ.2⟩, Subgroup.mem_inf.2 ⟨hδ.1, hδ.2⟩, ?_⟩
    apply Subtype.ext
    funext w
    rfl
  · rintro ⟨δ, hδ, h⟩
    rw [Subgroup.mem_inf] at hδ
    refine ⟨⟨δ.1, by rw [← hU]; exact δ.2⟩, Subgroup.mem_inf.2 ⟨hδ.1, hδ.2⟩, ?_⟩
    apply Subtype.ext
    have h' := congrArg (fun x : RealPts (scaleSpace V n hn) => (x : InfinitePlace E → GL (Fin N) ℂ)) h
    rw [coe_realScale] at h'
    rw [← h']
    funext w
    rfl
end GroundTheory.Heights₂.Heights.NineStatements
