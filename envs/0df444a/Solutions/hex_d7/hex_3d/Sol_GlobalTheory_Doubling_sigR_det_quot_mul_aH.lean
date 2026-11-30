-- Prove2me | solution 1 for GlobalTheory.Doubling.sigR_det_quot_mul_aH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:53:32.084775+00:00
-- url     : https://prove2.me/submissions/daa62af5-7346-4387-af51-4dd2ec259a06

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_28.hex_bc.Thm_GlobalTheory_Doubling_isUnit_det_JR
import Theorems.hex_9e.hex_c6.Thm_GlobalTheory_Doubling_det_quot_mul_det_levi
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.val_aOf



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {m n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {R σ Q} (h : Q = dblGram finSumFinEquiv J)
include h
namespace GlobalTheory.Doubling
theorem _root_.solution (hJ : J.det ≠ 0) (p : siegelH R σ Q) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ (quotMat finSumFinEquiv (matHom R σ Q p).1).det * (aH R σ Q p).1 = 1 := by
  have hM : cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ) (matHom R σ Q (p : HA R σ Q)).1 *
      dblGram finSumFinEquiv (JR R J) * (matHom R σ Q (p : HA R σ Q)).1 = dblGram finSumFinEquiv (JR R J) := by
    rw [← JR_dblGram, ← h]
    exact Subtype.prop (p : HA R σ Q)
  have e1 := det_quot_mul_det_levi finSumFinEquiv (isUnit_det_JR (R := R) hJ) hM (mem_siegelOf.1 p.2)
  rw [val_aOf]
  exact e1
end GlobalTheory.Doubling
