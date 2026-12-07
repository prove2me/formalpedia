-- Prove2me | solution 2 for GlobalTheory.ThetaFiresLinear.exists_linear_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:15:32.562484+00:00
-- url     : https://prove2.me/submissions/6d1071ef-9547-4413-b956-a8209d9a7c3b

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_fc.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ThetaKernelFiring
import Definitions.hex_42.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaPrimeMultiplicity
import Definitions.hex_05.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaPrimeMultOfFiresAt
import Theorems.hex_ba.hex_4d.Thm_P2M_GlobalTheory_ThetaFiresLinear_exists_isThetaP__975dc70e720c
import Theorems.hex_e2.hex_be.Thm_GlobalTheory_ThetaFiresLinear_exists_linear_choice
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaFiresLinear
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {G' H' S' Sinf TK Tau : Type} [MeasurableSpace H'] [AddCommGroup S'] [Module ℂ S'] [AddCommGroup Sinf] [Module ℂ Sinf]
  [AddCommGroup TK] [Module ℂ TK] [AddCommGroup Tau] [Module ℂ Tau]
namespace GlobalTheory.ThetaFiresLinear
theorem _root_.solution {ι X : Type} [AddCommGroup X] [Module ℂ X] {M : ι → Type} [∀ a, AddCommGroup (M a)]
    [∀ a, Module ℂ (M a)] (low : ∀ a, Submodule ℂ (M a)) (W : Submodule ℂ (MultilinearMap ℂ M (G' → ℂ)))
    (ν : Measure H') (𝓕 : Set H') (th : G' → H' → S' → ℂ) (pt : Sinf → S')
    (thL : G' → H' → S' →ₗ[ℂ] ℂ) (ptL : Sinf →ₗ[ℂ] S') (h1 : ∀ g h s, th g h s = thL g h s) (h2 : ∀ s, pt s = ptL s)
    (io : (⨂[ℂ] a, low a) →ₗ[ℂ] Tau →ₗ[ℂ] Sinf) (ext : X →ₗ[ℂ] (H' → Tau))
    (h : ∀ x, (∀ e g, IntegrableOn (fun h => th g h (pt (io e (ext x h)))) 𝓕 ν) ∧
      ∃ U ∈ W, ∀ v : ∀ a, low a, U (fun a => (v a : M a)) = Lift.thetaPInt ν 𝓕 th pt io (ext x) (PiTensorProduct.tprod ℂ v)) :
    ∃ y : X →ₗ[ℂ] MultilinearMap ℂ M (G' → ℂ), (∀ x, y x ∈ W) ∧
      ∃ thP : LinearMap.range ext →ₗ[ℂ] ((⨂[ℂ] a, low a) →ₗ[ℂ] (G' → ℂ)),
        Lift.IsThetaP ν 𝓕 th pt io (LinearMap.range ext) thP ∧
          ∀ (x : X) (v : ∀ a, low a), y x (fun a => (v a : M a)) = thP (ext.rangeRestrict x) (PiTensorProduct.tprod ℂ v) := by
  obtain ⟨thP, hP⟩ := exists_isThetaP' ν 𝓕 th pt thL ptL h1 h2 io (LinearMap.range ext) (by
    rintro ⟨_, x, rfl⟩ e g
    exact (h x).1 e g)
  let r : MultilinearMap ℂ M (G' → ℂ) →ₗ[ℂ] ((∀ a, low a) → G' → ℂ) :=
    { toFun := fun U v => U fun a => (v a : M a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p : ((⨂[ℂ] a, low a) →ₗ[ℂ] (G' → ℂ)) →ₗ[ℂ] ((∀ a, low a) → G' → ℂ) :=
    { toFun := fun U v => U (PiTensorProduct.tprod ℂ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨y, hy, hr⟩ := exists_linear_choice W r (p ∘ₗ thP ∘ₗ ext.rangeRestrict) fun x => by
    obtain ⟨U, hU, hv⟩ := (h x).2
    exact ⟨U, hU, funext fun v => funext fun g =>
      (congrFun (hv v) g).trans (hP.eq (ext.rangeRestrict x) (PiTensorProduct.tprod ℂ v) g).symm⟩
  exact ⟨y, hy, thP, hP, fun x v => congrFun (hr x) v⟩
end GlobalTheory.ThetaFiresLinear
