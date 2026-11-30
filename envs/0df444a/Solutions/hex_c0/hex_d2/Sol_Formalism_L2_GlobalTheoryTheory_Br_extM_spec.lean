-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.extM_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:35:55.784796+00:00
-- url     : https://prove2.me/submissions/7566f089-f093-452f-a9f0-0c5904f71831

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
import Theorems.hex_62.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_Br_extendOne_mul_inclusion
import Theorems.hex_fe.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_Br_extendOne_mulVec_single_last
import Theorems.hex_5d.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_Br_det_extendOne
import Theorems.hex_48.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_Br_eN_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution {E : Type} [Field E] (φ : E →+* R) (A : Matrix (Fin (n + 1)) (Fin n) E) (z : Fin (n + 1) → E)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (hBA : B * inclusionAlt = A) (hBz : B *ᵥ Pi.single (Fin.last n) 1 = z) (hB : IsUnit B.det)
    (g : Matrix (Fin n) (Fin n) R) :
    extM φ B g * A.map φ = A.map φ * g ∧ extM φ B g *ᵥ (fun a => φ (z a)) = (fun a => φ (z a)) ∧
      (IsUnit g.det → IsUnit (extM φ B g).det) := by
  have hBu : IsUnit (B.map φ).det := by
    have e1 : (B.map φ).det = φ B.det := (RingHom.map_det φ B).symm
    rw [e1]
    exact hB.map φ
  have hinv : (B.map φ)⁻¹ * B.map φ = 1 := Matrix.nonsing_inv_mul _ hBu
  have hA : A.map φ = B.map φ * inclusionAlt := by
    rw [← hBA, Matrix.map_mul, eN_map]
  have hz : (fun a => φ (z a)) = B.map φ *ᵥ Pi.single (Fin.last n) 1 := by
    rw [← hBz]
    ext a
    simp only [Matrix.mulVec, dotProduct, map_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    by_cases hk : k = Fin.last n
    · subst hk; simp
    · simp [Pi.single_apply, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, extM, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (B.map φ)⁻¹, hinv,
      Matrix.one_mul, extendOne_mul_inclusion, ← Matrix.mul_assoc]
  · rw [hz, extM, Matrix.mulVec_mulVec, Matrix.mul_assoc _ _ (B.map φ), hinv, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, extendOne_mulVec_single_last]
  · intro hg
    rw [extM, Matrix.det_mul, Matrix.det_mul]
    refine (hBu.mul ?_).mul ?_
    · rw [det_extendOne]; exact hg
    · exact Matrix.isUnit_nonsing_inv_det _ hBu
end Formalism.L2.GlobalTheoryTheory.Br
