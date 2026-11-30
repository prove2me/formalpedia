-- Prove2me | solution 1 for GlobalTheory.PrimLift.SphericalEisensteinCover.continuous_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:50.272725+00:00
-- url     : https://prove2.me/submissions/2dfdfd6f-57af-4284-aac1-e8456cf2e88d

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_f0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMap
import Theorems.hex_23.hex_8f.Thm_GlobalTheory_PrimLift_SphericalEisensteinCover_mem_graph_iff
import Theorems.hex_2d.hex_b0.Thm_GlobalTheory_PrimLift_Etale_isOpen_graph
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open GlobalTheory.PrimLift
open GlobalTheory GlobalTheory.PrimLift GlobalTheory.PrimLift.SphericalEisensteinCover
variable {X : Type} [TopologicalSpace X] {P : Set X → (X → ℂ) → Prop}
namespace GlobalTheory.PrimLift.SphericalEisensteinCover
theorem _root_.solution
    (hopen : ∀ O f, P O f → IsOpen O)
    (hmono : ∀ O O' f, P O f → IsOpen O' → O' ⊆ O → P O' f)
    (hadd : ∀ O f (c : ℂ), P O f → P O (fun y => f y + c))
    (hcov : ∀ x, ∃ O f, x ∈ O ∧ P O f) :
    Continuous (Etale.proj P) := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  intro e he
  obtain ⟨O1, f1, h1, hP1⟩ := hcov (Etale.proj P e)
  have hP' : P (O1 ∩ V) (fun y => f1 y + (e.val - f1 (Etale.proj P e))) :=
    hadd _ _ _ (hmono _ _ _ hP1 ((hopen _ _ hP1).inter hV) Set.inter_subset_left)
  refine ⟨_, ?_, Etale.isOpen_graph hP', ?_⟩
  · intro e' he'
    exact ((mem_graph_iff e').1 he').1.2
  · rw [mem_graph_iff]
    refine ⟨⟨h1, he⟩, ?_⟩
    simp
end GlobalTheory.PrimLift.SphericalEisensteinCover
