-- Prove2me | solution 2 for GlobalTheory.TiedUnif.exists_ext_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:26:12.793662+00:00
-- url     : https://prove2.me/submissions/5dc49e32-afad-498c-8523-5548204f2bdd

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_TiedUnif_exists_bases
import Theorems.hex_1d.hex_ec.Thm_GlobalTheory_TiedUnif_equivFun_eq_crd
import Theorems.hex_ec.hex_50.Thm_Formalism_IndefR_FWT_rhoB_crd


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
namespace GlobalTheory.TiedUnif
theorem _root_.solution (F : FormsL L K WL W G) (h : F.IsKsForm) (e : C ≃ₗ[K] F.WK) (ρC : G →* (C →ₗ[K] C)) :
    ∃ ρ : G →* (WL →ₗ[L] WL), ∀ g f, ρ g (e f : WL) = (e (ρC g f) : WL) := by
  obtain ⟨n, b, B, hB⟩ := exists_bases F h e
  refine ⟨(B.equivFun.symm.conjRingEquiv : _ →* _).comp (rhoB L b ρC), fun g f => ?_⟩
  show B.equivFun.symm (rhoB L b ρC g (B.equivFun (e f : WL))) = _
  rw [equivFun_eq_crd hB, rhoB_crd, ← equivFun_eq_crd hB, LinearEquiv.symm_apply_apply]
end GlobalTheory.TiedUnif
