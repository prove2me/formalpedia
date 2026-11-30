-- Prove2me | solution 1 for Formalism.IndefR.RecTie.ProjTie.eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:41.534298+00:00
-- url     : https://prove2.me/submissions/2d6db754-8a1b-4b66-94fc-2268daeeced5

import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.RecTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {N : Type*} [AddCommGroup N] [Module ℂ N]
namespace Formalism.IndefR.RecTie
namespace ProjTie
theorem _root_.solution {Y : Type*} {C : Submodule ℂ N} {ip : N → N → ℂ} {j : X ≃ₗ[ℂ] C} {f : Y → X} {g : Y → N}
    (hH : HilbTie C ip j) (hP : ProjTie C ip j f g) (y : Y) (hy : g y ∈ C) : ((j (f y) : C) : N) = g y := by
  have h1 : f y = j.symm ⟨g y, hy⟩ := by
    refine ext_inner_left ℂ fun x => ?_
    rw [hP x y, hH x (j.symm ⟨g y, hy⟩), LinearEquiv.apply_symm_apply]
  rw [h1, LinearEquiv.apply_symm_apply]
end ProjTie
end Formalism.IndefR.RecTie
