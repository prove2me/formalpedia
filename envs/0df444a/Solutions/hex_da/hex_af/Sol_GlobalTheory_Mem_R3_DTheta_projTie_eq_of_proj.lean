-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.projTie_eq_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:49.726494+00:00
-- url     : https://prove2.me/submissions/6640ef8a-b63f-4174-b29b-83235ed56f94

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {N : Type*} [AddCommGroup N] [Module ℂ N]
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution {Y : Type*} {C : Submodule ℂ N} {ip : N → N → ℂ} {j : X ≃ₗ[ℂ] C} {f : Y → X} {g : Y → N}
    (hH : HilbTie C ip j) (hP : ProjTie C ip j f g) (y : Y) (p : N) (hp : p ∈ C)
    (hip : ∀ c ∈ C, ip c (g y) = ip c p) : ((j (f y) : C) : N) = p := by
  have h1 : f y = j.symm ⟨p, hp⟩ := by
    refine ext_inner_left ℂ fun x => ?_
    rw [hP x y, hH x (j.symm ⟨p, hp⟩), LinearEquiv.apply_symm_apply]
    exact hip _ (j x).2
  rw [h1, LinearEquiv.apply_symm_apply]
end GlobalTheory.Mem.R3.DTheta
