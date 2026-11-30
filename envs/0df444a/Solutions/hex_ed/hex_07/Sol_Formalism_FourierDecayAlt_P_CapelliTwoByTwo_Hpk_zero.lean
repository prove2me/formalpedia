-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CapelliTwoByTwo.Hpk_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:13:07.631264+00:00
-- url     : https://prove2.me/submissions/e5267842-7cc2-4e4f-88db-7a32203f5e8b

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_39.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliTwoByTwo
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CapelliTwoByTwo
namespace Formalism.FourierDecayAlt.P.CapelliTwoByTwo
theorem _root_.solution (r : ℕ) (a : Fin (2 * r + 0 + 1)) :
    Hpk 0 r a ⟨r, by omega⟩ = if a = ⟨r, by omega⟩ then -1 else 0 := by
  by_cases ha : a = ⟨r, by omega⟩
  · subst ha
    simp [Hpk]
  · rw [if_neg ha]
    have hv : a.val ≠ r := fun h => ha (Fin.ext h)
    simp only [Hpk]
    rw [if_neg (by omega), if_neg (by omega),
      if_neg (fun h => ha h.2.2)]
end Formalism.FourierDecayAlt.P.CapelliTwoByTwo
