-- Prove2me | solution 1 for UpperTheory.PicD.Data.Rel.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:18:56.618896+00:00
-- url     : https://prove2.me/submissions/5747b83b-9f1c-4456-949c-b0a9a4ef8d55

import Definitions.hex_ce.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TorsorRelSelfIffExistsCoboundary
import Definitions.hex_c3.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsInvertibleModuleOfLocallyTrivialCocycle
import Definitions.hex_fd.hex_99.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_InvertibleModuleEquivOfSameCocycle
import Definitions.hex_c4.hex_8e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelAddTensorProductOfRel
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicMain
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_56.hex_15.Thm_GlobalTheory_SymAlg_baseChangeEquiv_tmul
import Theorems.hex_26.hex_13.Thm_UpperTheory_PicD_theta_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.SymAlg.baseChangeEquiv_tmul
attribute [local simp] UpperTheory.PicD.theta_apply



set_option autoImplicit false
open CategoryTheory TensorProduct
open UpperTheory UpperTheory.PicD UpperTheory.PicD.Data
variable (P : Data)
namespace UpperTheory.PicD.Data
namespace Rel
theorem _root_.solution {A : Type} [CommRing A] {z : P.S1.obj (CommRingCat.of A)} {M M' : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (h : P.Rel z M) (e : M ≃ₗ[A] M') : P.Rel z M' := by
  obtain ⟨C, i1, i2, hff, het, w, g, t, ht⟩ := h
  refine ⟨C, i1, i2, hff, het, w, g, t ∘ₗ e.symm.toLinearMap, ?_⟩
  have hfun : ⇑(LinearMap.liftBaseChange C (t ∘ₗ e.symm.toLinearMap)) =
      ⇑(LinearMap.liftBaseChange C t) ∘ ⇑(LinearEquiv.baseChange A C M' M e.symm) := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c m => simp [LinearMap.liftBaseChange_tmul]
    | add x y hx hy =>
      simp only [Function.comp_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  refine Triv.mk ht.dw ht.hg (fun m => ht.ht (e.symm m)) ?_
  rw [hfun]
  exact ht.bij.comp (LinearEquiv.bijective _)
end Rel
end UpperTheory.PicD.Data
