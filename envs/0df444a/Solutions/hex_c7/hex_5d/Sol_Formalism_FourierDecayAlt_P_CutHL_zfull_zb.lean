-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.zfull_zb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:58:11.218293+00:00
-- url     : https://prove2.me/submissions/fc140e78-48e7-4135-8193-180a3d1c812f

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_7f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLNf
import Theorems.hex_d6.hex_9d.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_apply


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
namespace Formalism.FourierDecayAlt.P.CutHL
theorem _root_.solution {j : ℕ} (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (a b : Fin (j + 1)) :
    zfull Z τ a b = C3.Zb j 1 Z τ a.val b.val := by
  rw [zfull_apply]
  unfold C3.Zb
  have := a.isLt; have := b.isLt
  by_cases h1 : a.val < j ∧ b.val < j
  · rw [dif_pos h1, dif_pos h1.1, dif_pos h1.2]
  · rw [dif_neg h1]
    by_cases ha : a.val < j
    · have hb : ¬ b.val < j := fun hb => h1 ⟨ha, hb⟩
      rw [dif_pos ha, dif_neg hb, if_neg (fun h => by omega)]
    · rw [dif_neg ha]
      by_cases h2 : a.val = j ∧ b.val = j
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
end Formalism.FourierDecayAlt.P.CutHL
