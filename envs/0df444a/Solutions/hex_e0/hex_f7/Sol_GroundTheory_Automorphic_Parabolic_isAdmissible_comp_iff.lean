-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isAdmissible_comp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:48:18.488374+00:00
-- url     : https://prove2.me/submissions/c98f266c-b30a-4d72-91f2-8f7ff77c2968

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Theorems.hex_1a.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_fixedVectors_comp
import Theorems.hex_5c.hex_86.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_comp_iff
import Theorems.hex_04.hex_bb.Thm_GroundTheory_Automorphic_Parabolic_coe_map_eq_image
import Theorems.hex_54.hex_91.Thm_GroundTheory_Automorphic_Parabolic_map_comap_eq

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution :
    IsAdmissible (σ.comp e.toMulEquiv.toMonoidHom) ↔ IsAdmissible σ := by
  refine and_congr (isSmooth_comp_iff e σ) ⟨fun h K hKc hKo => ?_, fun h K hKc hKo => ?_⟩
  · have hc : IsCompact ((K.comap e.toMulEquiv.toMonoidHom : Subgroup G) : Set G) := by
      rw [Subgroup.coe_comap]
      exact e.toHomeomorph.isCompact_preimage.2 hKc
    have ho : IsOpen ((K.comap e.toMulEquiv.toMonoidHom : Subgroup G) : Set G) := by
      rw [Subgroup.coe_comap]
      exact hKo.preimage e.continuous
    have := h _ hc ho
    rw [fixedVectors_comp, map_comap_eq] at this
    exact this
  · rw [fixedVectors_comp]
    refine h _ ?_ ?_
    · rw [coe_map_eq_image]
      exact hKc.image e.continuous
    · rw [coe_map_eq_image]
      exact e.toHomeomorph.isOpenMap _ hKo
end GroundTheory.Automorphic.Parabolic
