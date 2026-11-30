-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.djU_ne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:56:24.749786+00:00
-- url     : https://prove2.me/submissions/cbf9329f-b542-4ed8-aebe-9281f2dd8e0d

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Theorems.hex_bb.hex_35.Thm_Formalism_FourierDecayAlt_P_PBI_djU_eq
import Theorems.hex_32.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (g : B.Mat k (j + ρ)) : DjU k j ρ g ≠ 0 ↔ (bk31 g).det ≠ 0 := by
  rw [djU_eq, Matrix.det_mul]
  have hW := (wMat_det j).ne_zero
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h; exact mul_ne_zero hW h
end Formalism.FourierDecayAlt.P.PBI
