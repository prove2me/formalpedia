-- Prove2me | solution 1 for GlobalTheory.Amp.SecBound.inv_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:49:41.268458+00:00
-- url     : https://prove2.me/submissions/82a4f19a-4600-405c-a6de-7c449e60fd58

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_ff.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorantStatement
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_dd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelHeightBoundSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SecBound
variable {k r : ℕ}
namespace GlobalTheory.Amp.SecBound
theorem _root_.solution {a : Fin r → ℝ} (ha : ∀ b, 0 < a b) :
    (Matrix.diagonal fun b => (a b : ℂ))⁻¹ = Matrix.diagonal fun b => (a b : ℂ)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext b
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (ha b).ne')
end GlobalTheory.Amp.SecBound
