-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.norm_dLR_const_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:57:27.721145+00:00
-- url     : https://prove2.me/submissions/30226c4c-3f7d-4a02-867e-b2529734f47c

import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem aux0 (a : E) : ∀ v : List (B.Mat k r),
    B.Rw v (fun _ => a) = (fun _ => a) ∨ B.Rw v (fun _ => a) = (fun _ => (0 : E))
  | [] => Or.inl rfl
  | X :: v => by
    right
    funext g
    simp only [B.Rw, List.foldr_cons]
    rcases aux0 a v with h | h
    · simp only [B.Rw] at h
      rw [h]; simp [RdV]
    · simp only [B.Rw] at h
      rw [h]; simp [RdV]


theorem aux1 (a : E) (u v : List (B.Mat k r)) :
    B.dLR u v (fun _ => a) = (fun _ => a) ∨ B.dLR u v (fun _ => a) = (fun _ => (0 : E)) := by
  induction u with
  | nil => exact aux0 a v
  | cons X u ih =>
    right
    simp only [Formalism.FourierDecayAlt.B.dLR, List.foldr_cons] at ih ⊢
    rcases ih with h | h <;> (rw [h]; funext g; simp [Formalism.FourierDecayAlt.B.LdV])


theorem solution (a : E) (u v : List (B.Mat k r)) (g : B.Mat k r) : ‖B.dLR u v (fun _ => a) g‖ ≤ ‖a‖ := by
    rcases aux1 a u v with h | h <;> simp [h]
