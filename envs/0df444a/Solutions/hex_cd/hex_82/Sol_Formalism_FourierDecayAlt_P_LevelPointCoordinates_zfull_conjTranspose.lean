-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:38:01.045497+00:00
-- url     : https://prove2.me/submissions/99b4fc67-c368-43a5-94bb-81e953897bd8

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_d6.hex_9d.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_apply
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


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
variable {j : ℕ}
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem _root_.solution (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) :
    (zfull Z τ)ᴴ = zfull Zᴴ (star τ) := by
  ext a b
  rw [Matrix.conjTranspose_apply, zfull_apply, zfull_apply]
  by_cases h1 : a.val < j ∧ b.val < j
  · rw [dif_pos ⟨h1.2, h1.1⟩, dif_pos h1, Matrix.conjTranspose_apply]
  · rw [dif_neg (by tauto), dif_neg h1]
    by_cases h2 : a.val = j ∧ b.val = j
    · rw [if_pos ⟨h2.2, h2.1⟩, if_pos h2]
    · rw [if_neg (by tauto), if_neg h2, star_zero]
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
