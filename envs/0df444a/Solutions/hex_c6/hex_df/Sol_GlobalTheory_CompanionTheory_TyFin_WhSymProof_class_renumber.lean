-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.WhSymProof.class_renumber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:36.294366+00:00
-- url     : https://prove2.me/submissions/4111d91e-5f7e-4a51-885c-51a8cbf105b1

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_fd.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetry
import Theorems.hex_a9.hex_53.Thm_GlobalTheory_CompanionTheory_TyFin_WhSymProof_glEquiv_trans_perm
import Theorems.hex_78.hex_a9.Thm_GlobalTheory_SerOSys_TranspLabel_glEquiv_perm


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
theorem _root_.solution (χ : GL κ K → ℂ) (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) (e e' : ι ≃ κ) (x : GL ι K) :
    χ (glEquiv K e x) = χ (glEquiv K e' x) := by
  rw [glEquiv_trans_perm e e' x, GlobalTheory.SerOSys.TranspLabel.glEquiv_perm, hχ]
end GlobalTheory.CompanionTheory.TyFin.WhSymProof
