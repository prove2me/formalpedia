-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.aeval_laplacian_sliceL_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:59:54.911572+00:00
-- url     : https://prove2.me/submissions/25d32e6b-94a8-487e-9c10-8ae3b818eebc

import Mathlib
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_48.hex_2b.Thm_GroundTheory_Automorphic_AutomorphicForm_cuspForms_le_automorphicForms
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_28.hex_53.Thm_GroundTheory_Automorphic_AutomorphicForm_map_aeval_apply_of_intertwine
import Theorems.hex_ed.hex_05.Thm_GroundTheory_Automorphic_AutomorphicForm_rightUAction_laplacianU
import Theorems.hex_bc.hex_f7.Thm_GroundTheory_Automorphic_AutomorphicForm_sliceL_uAction
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open MeasureTheory Filter Topology NumberField AutomorphicForm CuspidalSpectrum Reduction RightCosetSpace
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (isExpLieAlgebra K n).lieSubalgebra) (P : Polynomial ℂ) {φ : cuspForms K n}
    (hφ : Polynomial.aeval (uActionCusp K n (laplacianU K n b)) P φ = 0) (g : AdelicGLn.AdelicGL K n) :
    Polynomial.aeval ((isExpLieAlgebra K n).laplacian (F := ℂ) b) P
      (sliceL g ⟨(φ : AdelicGLn.AdelicGL K n → ℂ), φ.2.1.isSmooth.1⟩) = 0 := by
  set incl : cuspForms K n →ₗ[ℂ] archSmooth K n :=
    Submodule.inclusion (cuspForms_le_automorphicForms.trans automorphicForms_le_archSmooth)
  have h1 := map_aeval_apply_of_intertwine incl (A := uActionCusp K n (laplacianU K n b))
    (B := uAction (laplacianU K n b)) (fun m => rfl) P φ
  rw [hφ, map_zero] at h1
  have h2 := map_aeval_apply_of_intertwine (sliceL g) (A := uAction (laplacianU K n b))
    (B := (isExpLieAlgebra K n).laplacian (F := ℂ) b)
    (fun m => by rw [sliceL_uAction, rightUAction_laplacianU]) P (incl φ)
  rw [← h1, map_zero] at h2
  exact h2.symm
end GroundTheory.Automorphic.UnitaryAdmissible
