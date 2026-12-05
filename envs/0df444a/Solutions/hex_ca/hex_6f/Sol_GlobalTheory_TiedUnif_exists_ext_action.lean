-- Prove2me | solution 1 for GlobalTheory.TiedUnif.exists_ext_action
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:54:50.826186+00:00
-- url     : https://prove2.me/submissions/c83c36ab-9d13-4d7b-aa2a-9cb966192673

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_ec.hex_50.Thm_Formalism_IndefR_FWT_rhoB_crd
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_TiedUnif_exists_bases
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open NumberField IsDedekindDomain Module
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
section Gen
variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C] {n : ℕ}
  {H : Type} [AddCommGroup H] [Module ℂ H] {X : Type} [AddCommGroup X] [Module ℂ X]
private theorem portHelperfbc0ff3479c3 (b : Basis (Fin n) K C) (f : C) (k : Fin n) : crd L b f k = algebraMap K L (b.repr f k) := rfl
end Gen
end Formalism.IndefR.FWT
end
end


section
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
namespace GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Form
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C]
  {WL : Type} [AddCommGroup WL] [Module L WL] [Module K WL] [IsScalarTower K L WL]
  {W : (L →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)] {G : Type} [Group G]
private theorem portHelperb3338ae087b4 {F : FormsL L K WL W G} {e : C ≃ₗ[K] F.WK} {n : ℕ} {b : Basis (Fin n) K C} {B : Basis (Fin n) L WL}
    (hB : ∀ k, B k = (e (b k) : WL)) (f : C) : B.equivFun (e f : WL) = crd L b f := by
  rw [← LinearEquiv.eq_symm_apply, Basis.equivFun_symm_apply]
  conv_lhs => rw [← b.sum_repr f]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Formalism.IndefR.FWT.portHelperfbc0ff3479c3, hB, algebraMap_smul]
end Form
end GlobalTheory.TiedUnif
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C]
  {WL : Type} [AddCommGroup WL] [Module L WL] [Module K WL] [IsScalarTower K L WL]
  {W : (L →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)] {G : Type} [Group G]
variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem solution (F : FormsL L K WL W G) (h : F.IsKsForm) (e : C ≃ₗ[K] F.WK) (ρC : G →* (C →ₗ[K] C)) :
    ∃ ρ : G →* (WL →ₗ[L] WL), ∀ g f, ρ g (e f : WL) = (e (ρC g f) : WL) := by
  obtain ⟨n, b, B, hB⟩ := exists_bases F h e
  refine ⟨(B.equivFun.symm.conjRingEquiv : _ →* _).comp (rhoB L b ρC), fun g f => ?_⟩
  show B.equivFun.symm (rhoB L b ρC g (B.equivFun (e f : WL))) = _
  rw [GlobalTheory.TiedUnif.portHelperb3338ae087b4 hB, rhoB_crd, ← GlobalTheory.TiedUnif.portHelperb3338ae087b4 hB, LinearEquiv.symm_apply_apply]
