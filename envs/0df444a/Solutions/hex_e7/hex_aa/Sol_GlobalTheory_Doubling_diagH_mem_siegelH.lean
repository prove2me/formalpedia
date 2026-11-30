-- Prove2me | solution 1 for GlobalTheory.Doubling.diagH_mem_siegelH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:43:49.873462+00:00
-- url     : https://prove2.me/submissions/e82225e4-230c-435c-aa29-f3ceced06926

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {m n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {R σ Q} (h : Q = dblGram finSumFinEquiv J)
variable {R' : Type} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
namespace GlobalTheory.Doubling
theorem _root_.solution [Nontrivial R] {γ : UJ (σ : E →+* E) Q} :
    diagH σ Q R γ ∈ siegelH R σ Q ↔ γ ∈ siegelRat σ Q := by
  have hinj : Function.Injective (inclR (F := F) R : E → R ⊗[F] E) := by
    have : Nontrivial (R ⊗[F] E) :=
      (Algebra.TensorProduct.includeLeft_injective (S := F) (FaithfulSMul.algebraMap_injective F E)).nontrivial
    exact RingHom.injective _
  rw [mem_siegelOf, mem_siegelOf, keepsDiag_iff, keepsDiag_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change inclR (F := F) R _ + inclR (F := F) R _ = inclR (F := F) R _ + inclR (F := F) R _ ↔ _
  rw [← map_add, ← map_add, hinj.eq_iff]
end GlobalTheory.Doubling
