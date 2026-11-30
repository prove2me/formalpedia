-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.WhSymProof.wh_renumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:20:41.670108+00:00
-- url     : https://prove2.me/submissions/c38a5348-f982-4985-8d67-aecb07aa7196

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_fd.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetry
import Theorems.hex_95.hex_29.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_wh_eq_of_equiv
import Theorems.hex_d0.hex_2c.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_glEquiv_mem_patSet
import Theorems.hex_6c.hex_f4.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_patChar_glEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin GlobalTheory.CompanionTheory.TyFin.WhSymProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.CompanionTheory.TyFin.WhSymProof
theorem _root_.solution (Φ : κ → κ → Prop) (E : κ → κ → K) (ψ₀ : AddChar K ℂ) (χ : GL κ K → ℂ) (e : ι ≃ κ) :
    wh (fun i j => Φ (e i) (e j)) (fun i j => E (e i) (e j)) ψ₀ (fun x => χ (glEquiv K e x)) =
      wh Φ E ψ₀ χ :=
  wh_eq_of_equiv (glEquiv K e).toEquiv _ _ _ _ ψ₀ _ _ (fun x => glEquiv_mem_patSet Φ e x)
    (fun x => patChar_glEquiv E ψ₀ e x) (fun _ => rfl)
end GlobalTheory.CompanionTheory.TyFin.WhSymProof
