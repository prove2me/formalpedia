-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.level_point_eq_block_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:08.54243+00:00
-- url     : https://prove2.me/submissions/26fe0b54-7a35-43bb-921c-df6439f19c02

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem _root_.solution (hj : j + 1 ≤ r) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (γ : B.Mat k (r - (j + 1))) :
    x0 k r j hj Z τ γ = D.castM (by omega : j + 1 + (r - (j + 1)) = r)
      (U.blk3 0 0 (((zfull Z τ)ᴴ)⁻¹ * G.wMat (j + 1)) 0 γ 0 (G.wMat (j + 1) * zfull Z τ) 0 0) := rfl
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
