-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_SchurOrthogonality_pairing_add___3c087a757980
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:43:19.579254+00:00
-- url     : https://prove2.me/submissions/1e5ca7bb-140b-46da-8b94-2e7b0bf9d18f

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_d3.hex_bc.Thm_GroundTheory_Automorphic_SchurOrthogonality_integrable_coeffProd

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
variable {Z ν} {π : Representation ℂ G V} {σ : Representation ℂ G W}
  [ν.IsInvInvariant] (hπ : IsSquareIntegrable Z ν π) (hσ : IsSquareIntegrable Z ν σ)
  (hc : SameCentralCharacter Z π σ) (hπs : IsSmooth π) (hσs : IsSmooth σ)
include hπ hσ hc hπs hσs
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (v : V) (φ₁ φ₂ : smoothVectors (Representation.dual π)) (w : W)
    (ψ : smoothVectors (Representation.dual σ)) :
    pairing Z ν π σ v ((φ₁ + φ₂ : smoothVectors (Representation.dual π)) : Module.Dual ℂ V) w ψ =
      pairing Z ν π σ v φ₁ w ψ + pairing Z ν π σ v φ₂ w ψ := by
  unfold pairing
  rw [← integral_add (integrable_coeffProd hπ hσ hc hπs hσs v φ₁ w ψ)
    (integrable_coeffProd hπ hσ hc hπs hσs v φ₂ w ψ)]
  congr 1
  funext q
  simp only [coeffProd, Submodule.coe_add, LinearMap.add_apply, add_mul]
end GroundTheory.Automorphic.SchurOrthogonality
