-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.exists_smul_of_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:21.333996+00:00
-- url     : https://prove2.me/submissions/30b23f6b-ebc3-4e19-b7bb-b79a03170d55

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_62.hex_ae.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_intertwiningMap
import Theorems.hex_07.hex_0a.Thm_GroundTheory_Automorphic_algebraMap_intertwiningMap_bijective_of_isSmooth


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
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution [SecondCountableTopology G] (hπ : IsAdmissible π)
    [π.IsIrreducible] (T : V →ₗ[ℂ] Module.Dual ℂ (smoothVectors (Representation.dual π)))
    (hT : ∀ h v ψ, T (π h v) ψ = T v (contragredient π h⁻¹ ψ)) :
    ∃ c : ℂ, ∀ v ψ, T v ψ = c * (ψ : Module.Dual ℂ V) v := by
  obtain ⟨E, hE⟩ := exists_intertwiningMap hπ.1 hπ T hT
  obtain ⟨c, hc⟩ := (algebraMap_intertwiningMap_bijective_of_isSmooth hπ.1).2 E
  refine ⟨c, fun v ψ => ?_⟩
  rw [hE, ← hc, Algebra.algebraMap_eq_smul_one]
  change (ψ : Module.Dual ℂ V) (c • v) = _
  rw [map_smul, smul_eq_mul]
end GroundTheory.Automorphic.SchurOrthogonality
