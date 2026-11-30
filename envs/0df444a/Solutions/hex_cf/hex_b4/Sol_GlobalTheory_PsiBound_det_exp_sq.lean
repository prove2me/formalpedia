-- Prove2me | solution 1 for GlobalTheory.PsiBound.det_exp_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:22.097149+00:00
-- url     : https://prove2.me/submissions/c533ac46-cba7-4699-bde3-3cb89fd86b0f

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_5f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepOnOfIsTau
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Dec.FormF
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.PsiBound
namespace GlobalTheory.PsiBound
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (h : inP ε Y) :
    (NormedSpace.exp Y).det * (NormedSpace.exp Y).det = 1 := by
  have hJ := Jm_mul_self ε
  have h1 : Jm ε * Y * Jm ε = -Y := by
    rw [Matrix.mul_assoc, h.2, Matrix.mul_neg, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have h2 : NormedSpace.exp (Jm ε * Y * Jm ε) = Jm ε * NormedSpace.exp Y * Jm ε :=
    Matrix.exp_units_conj (⟨Jm ε, Jm ε, hJ, hJ⟩ : (Matrix (Fin n) (Fin n) ℂ)ˣ) Y
  have h3 : (Jm ε).det * (Jm ε).det = 1 := by rw [← det_mul, hJ, det_one]
  have h4 : NormedSpace.exp (-Y) * NormedSpace.exp Y = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl Y).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  have h5 := congrArg Matrix.det h4
  rw [← h1, h2, det_mul, det_mul, det_mul, det_one] at h5
  linear_combination h5 - (NormedSpace.exp Y).det * (NormedSpace.exp Y).det * h3
end GlobalTheory.PsiBound
