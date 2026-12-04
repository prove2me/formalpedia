-- Prove2me | solution 1 for GlobalTheory.KFixIrr.TensProj.atPl_eq_zero_of_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:40:59.307349+00:00
-- url     : https://prove2.me/submissions/3b50c337-54d7-4583-b4e7-e503900d274d

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjective
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Theorems.hex_60.hex_84.Thm_GlobalTheory_FactorKernel_contr_atPl
import Theorems.hex_46.hex_7c.Thm_GlobalTheory_FactorKernel_dual_contr
import Theorems.hex_71.hex_54.Thm_GlobalTheory_PiTensorCommute_eq_zero_of_forall_dualDistrib


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.TensProj
open MvPolynomial Formalism.BasicNotions.TH
namespace GlobalTheory.KFixIrr.TensProj
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
    (w : ι) (F : Set (Module.End ℂ V)) (g : Module.End ℂ V) (hg : ∀ v, (∀ L ∈ F, L v = 0) → g v = 0)
    (T : ⨂[ℂ] _ : ι, V) (hT : ∀ L ∈ F, GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w L T = 0) :
    GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w g T = 0 := by
  apply GlobalTheory.PiTensorCommute.eq_zero_of_forall_dualDistrib
  intro f
  have hv : g (GlobalTheory.FactorKernel.contr w f T) = 0 := hg _ fun L hL => by
    rw [← GlobalTheory.FactorKernel.contr_atPl, hT L hL, map_zero]
  have h := GlobalTheory.FactorKernel.dual_contr w f (f w) (GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w g T)
  rw [GlobalTheory.FactorKernel.contr_atPl, hv, map_zero, Function.update_eq_self] at h
  exact h.symm
end GlobalTheory.KFixIrr.TensProj
