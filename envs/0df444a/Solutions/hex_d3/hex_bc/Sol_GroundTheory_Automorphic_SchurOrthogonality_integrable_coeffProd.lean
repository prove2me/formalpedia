-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.integrable_coeffProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:08:41.101965+00:00
-- url     : https://prove2.me/submissions/30200e4b-5e84-45c9-b622-9f1fdafa89bb

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_81.hex_99.Thm_GroundTheory_Automorphic_SchurOrthogonality_apply_out_inv
import Theorems.hex_a3.hex_2e.Thm_GroundTheory_Automorphic_SchurOrthogonality_continuous_apply_out
import Theorems.hex_e9.hex_77.Thm_GroundTheory_Automorphic_SchurOrthogonality_coeffProd_mul_mem
import Theorems.hex_04.hex_b2.Thm_GroundTheory_Automorphic_SchurOrthogonality_norm_coeff_mul_mem
import Theorems.hex_1c.hex_5e.Thm_GroundTheory_Automorphic_SchurOrthogonality_continuous_coeffProd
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
theorem _root_.solution [ν.IsInvInvariant] {π : Representation ℂ G V}
    {σ : Representation ℂ G W} (hπ : IsSquareIntegrable Z ν π) (hσ : IsSquareIntegrable Z ν σ)
    (hc : SameCentralCharacter Z π σ) (hπs : IsSmooth π) (hσs : IsSmooth σ) (v : V)
    (φ : smoothVectors (Representation.dual π)) (w : W)
    (ψ : smoothVectors (Representation.dual σ)) :
    Integrable (fun q : G ⧸ Z => coeffProd π σ v φ w ψ q.out) ν := by
  have ha := hπ.2 v φ
  have hb : MemLp (fun q : G ⧸ Z => ‖(ψ : Module.Dual ℂ W) (σ q.out w)‖) 2 ν := hσ.2 w ψ
  have hb' : MemLp ((fun q : G ⧸ Z => ‖(ψ : Module.Dual ℂ W) (σ q.out w)‖) ∘ Inv.inv) 2 ν :=
    hb.comp_measurePreserving (Measure.measurePreserving_inv ν)
  have hprod := ha.integrable_mul hb'
  refine hprod.mono' ?_ (ae_of_all _ fun q => ?_)
  · exact (continuous_apply_out (coeffProd_mul_mem hc v φ w ψ)
      (continuous_coeffProd hπs hσs v φ w ψ)).aestronglyMeasurable
  · simp only [coeffProd, norm_mul, Pi.mul_apply, Function.comp_apply]
    rw [apply_out_inv (F := fun g => ‖(ψ : Module.Dual ℂ W) (σ g w)‖)
      (norm_coeff_mul_mem hσ.1 w ψ)]
end GroundTheory.Automorphic.SchurOrthogonality
