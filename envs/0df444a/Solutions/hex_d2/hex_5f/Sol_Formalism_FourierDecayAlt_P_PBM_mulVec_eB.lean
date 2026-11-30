-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.mulVec_eB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:51:01.758232+00:00
-- url     : https://prove2.me/submissions/00a09e10-db4c-4e0e-85f4-ee19b2ef784f

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {ρ : ℕ} (M : B.Mat k (j + ρ)) (v : Fin (2 * (j + ρ) + k + 1) → ℂ) (x : Ix k j ρ) :
    (M *ᵥ v) (eB k j ρ x) = ∑ y, M (eB k j ρ x) (eB k j ρ y) * v (eB k j ρ y) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (eB k j ρ)]
end Formalism.FourierDecayAlt.P.PBM
