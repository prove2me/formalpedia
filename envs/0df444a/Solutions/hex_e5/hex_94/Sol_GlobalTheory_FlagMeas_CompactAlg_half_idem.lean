-- Prove2me | solution 1 for GlobalTheory.FlagMeas.CompactAlg.half_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:57:23.215513+00:00
-- url     : https://prove2.me/submissions/9124c632-2894-4acb-8931-af2bdd5df6c0

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}
namespace GlobalTheory.FlagMeas.CompactAlg
theorem _root_.solution (J R : Matrix (Fin n) (Fin n) ℂ) (hJ : J * J = 1) (hJR : J * R = R * J) (hRR : R * R = R)
    (s : ℂ) (hs : s * s = 1) :
    ((1 / 2 : ℂ) • (R + s • (J * R))) * ((1 / 2 : ℂ) • (R + s • (J * R))) = (1 / 2 : ℂ) • (R + s • (J * R)) := by
  have b1 : R * (J * R) = J * R := by rw [← mul_assoc, ← hJR, mul_assoc, hRR]
  have b2 : J * R * R = J * R := by rw [mul_assoc, hRR]
  have b3 : J * R * (J * R) = R := by rw [mul_assoc, b1, ← mul_assoc, hJ, one_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, b1, b2, b3, hRR, smul_smul s s, hs]
  module
end GlobalTheory.FlagMeas.CompactAlg
