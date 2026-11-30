-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.coeffProd_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:37.590815+00:00
-- url     : https://prove2.me/submissions/e3d7dd1b-65f8-4c7d-9b0d-3e4305a1690b

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_11.hex_5d.Thm_GroundTheory_Automorphic_SchurOrthogonality_rep_apply_inv_apply
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z ν}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution {π : Representation ℂ G V} {σ : Representation ℂ G W}
    (hc : SameCentralCharacter Z π σ) (v : V) (φ : Module.Dual ℂ V) (w : W)
    (ψ : Module.Dual ℂ W) : ∀ g, ∀ z ∈ Z, coeffProd π σ v φ w ψ (g * z) = coeffProd π σ v φ w ψ g := by
  intro g z hz
  obtain ⟨c, hv, hw⟩ := hc z hz
  have key : ∀ x : W, c * ψ (σ z⁻¹ x) = ψ x := by
    intro x
    rw [← smul_eq_mul, ← map_smul, ← hw, rep_apply_inv_apply]
  simp only [coeffProd, mul_inv_rev, map_mul, Module.End.mul_apply, hv, map_smul, smul_eq_mul]
  rw [← key (σ g⁻¹ w)]
  ring
end GroundTheory.Automorphic.SchurOrthogonality
