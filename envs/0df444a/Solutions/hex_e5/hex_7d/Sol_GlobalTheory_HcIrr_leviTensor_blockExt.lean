-- Prove2me | solution 1 for GlobalTheory.HcIrr.leviTensor_blockExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:08:08.853579+00:00
-- url     : https://prove2.me/submissions/c41a4e8f-0491-4f90-a99c-19a852ae825a

import Mathlib
import Definitions.hex_ef.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabLeBlockTri
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Theorems.hex_02.hex_d1.Thm_GlobalTheory_HcIrr_levi_blockExt_same
import Theorems.hex_89.hex_71.Thm_GlobalTheory_HcIrr_levi_blockExt_ne
import Theorems.hex_25.hex_72.Thm_GlobalTheory_HcIrr_leviTensor_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HcIrr
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}
variable (b : Fin r → Fin s) (lam : ∀ c : Fin s, FDRep ℂ (GL {i // b i = c} K))
namespace GlobalTheory.HcIrr
theorem _root_.solution (c : Fin s) (g : GL {i // b i = c} K) :
    leviTensor b lam (blockExt b c g) = PiTensorProduct.map
      (Function.update (fun c' => (LinearMap.id : (lam c' : Type) →ₗ[ℂ] (lam c' : Type))) c ((lam c).ρ g)) := by
  rw [leviTensor_apply]
  congr 1
  funext c'
  by_cases h : c' = c
  · subst h
    rw [levi_blockExt_same, Function.update_self]
  · rw [levi_blockExt_ne b h, Function.update_of_ne h, map_one]
    rfl
end GlobalTheory.HcIrr
