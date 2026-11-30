-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.UnipotentSums.mX_col_Xs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T17:09:28.311804+00:00
-- url     : https://prove2.me/submissions/25770d0b-3402-413e-bb86-698f62405c59

import Definitions.hex_12.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianXiVector
import Definitions.hex_85.hex_0a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CardInsertEmbedding
import Definitions.hex_52.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentSums

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.UnipotentSums
open C2x5 C2x6 FlagSpanVanishing HermitianXiVector
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.UnipotentSums
theorem _root_.solution (vX : Matrix (Fin r) (Fin r) ℂ) (p : Fin (2 * r + k + 1)) (a : Fin r) :
    C2.mX k r vX p (esI k r a) = if hp : r + k < p.val then (vXᴴ)⁻¹ ⟨2 * r + k - p.val, by omega⟩ a else 0 := by
  have ha := a.isLt
  have h1 : ¬ (esI k r a).val < r := by show ¬ 2 * r + k - a.val < r; omega
  have h2 : r + k < (esI k r a).val := by show r + k < 2 * r + k - a.val; omega
  simp only [C2.mX]
  by_cases hp1 : p.val < r
  · rw [dif_pos hp1, dif_neg h1, dif_neg (show ¬ r + k < p.val by omega)]
  · by_cases hp2 : r + k < p.val
    · rw [dif_neg hp1, dif_pos hp2, dif_pos h2, dif_pos hp2]
      exact congrArg _ (Fin.ext (by show 2 * r + k - (2 * r + k - a.val) = a.val; omega))
    · rw [dif_neg hp1, dif_neg hp2, dif_neg hp2, if_neg]
      intro h
      apply hp2
      rw [h]
      exact h2
end Formalism.FourierDecayAlt.P.UnipotentSums
