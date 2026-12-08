-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.level_point_eq_block_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:44:20.484516+00:00
-- url     : https://prove2.me/submissions/3632f3a2-f81e-48d6-b05f-7b7069cdbfcb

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
theorem solution (hj : j + 1 ≤ r) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (γ : B.Mat k (r - (j + 1))) :
    x0 k r j hj Z τ γ = D.castM (by omega : j + 1 + (r - (j + 1)) = r)
      (U.blk3 0 0 (((zfull Z τ)ᴴ)⁻¹ * G.wMat (j + 1)) 0 γ 0 (G.wMat (j + 1) * zfull Z τ) 0 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
