-- Prove2me | solution 1 for GroundTheory.Automorphic.expChartUnits_mem_maximalAtlas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:02:53.112843+00:00
-- url     : https://prove2.me/submissions/5d5a8360-c6ce-4e5a-bd38-14120f7f2e59

import Mathlib
import Definitions.hex_98.hex_5a.Def_GroundTheory_AutomorphicForms_RealGroupsLie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open NormedSpace Set
set_option linter.unusedSectionVars false
variable (𝕂 : Type*) [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
local notation "𝔢" => expPartialHomeomorph 𝕂 𝔸
namespace GroundTheory.Automorphic
theorem _root_.solution (g : 𝔸ˣ) (n : WithTop ℕ∞) :
    expChartUnits 𝕂 g ∈ IsManifold.maximalAtlas 𝓘(𝕂, 𝔸) n 𝔸ˣ := by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  obtain rfl : e' = _ := he'
  have h1 : (expChartUnits 𝕂 g).symm ≫ₕ
      Units.isOpenEmbedding_val.toOpenPartialHomeomorph (Units.val : 𝔸ˣ → 𝔸) ∈
      contDiffGroupoid n 𝓘(𝕂, 𝔸) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, preimage_id_eq, range_id, inter_univ]
      exact (contDiff_const.mul (contDiff_exp 𝕂 𝔸)).contDiffOn.congr (fun X _ => rfl)
    · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, preimage_id_eq, range_id, inter_univ]
      set e0 := Units.isOpenEmbedding_val.toOpenPartialHomeomorph (Units.val : 𝔸ˣ → 𝔸)
      have hmaps : MapsTo (fun a : 𝔸 => ((g⁻¹ : 𝔸ˣ) : 𝔸) * a)
          ((expChartUnits 𝕂 g).symm ≫ₕ e0).symm.source (𝔢).target := by
        intro a ha
        rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_target] at ha
        have hr : ((e0.symm a : 𝔸ˣ) : 𝔸) = a := e0.right_inv ha.1
        have := ha.2
        simp only [mem_preimage] at this
        change (((g⁻¹ * e0.symm a : 𝔸ˣ) : 𝔸)) ∈ (𝔢).target at this
        rwa [Units.val_mul, hr] at this
      refine ((contDiffOn_expPartialHomeomorph_symm 𝕂 𝔸).comp
        (contDiff_const.mul contDiff_id).contDiffOn hmaps).congr ?_
      intro a ha
      rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_target] at ha
      have hr : ((e0.symm a : 𝔸ˣ) : 𝔸) = a := e0.right_inv ha.1
      show (𝔢).symm (((g⁻¹ * e0.symm a : 𝔸ˣ) : 𝔸)) = _
      rw [Units.val_mul, hr]; rfl
  refine ⟨h1, ?_⟩
  have := (contDiffGroupoid n 𝓘(𝕂, 𝔸)).symm h1
  rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm] at this
end GroundTheory.Automorphic
