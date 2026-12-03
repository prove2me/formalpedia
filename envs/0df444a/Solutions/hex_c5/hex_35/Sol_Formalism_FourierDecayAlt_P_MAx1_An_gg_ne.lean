-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.gg_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:21:34.663944+00:00
-- url     : https://prove2.me/submissions/dae73cb1-4e7c-4e2a-a7e6-eeb8151bac79

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f4.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vz
import Theorems.hex_01.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vzb
import Theorems.hex_5b.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution (q : Qp r TT) : ((ggQ r TT : SmQ r TT) : Qp r TT → ℂ) q ≠ 0 := by
  rw [gg_apply, coordE_vz, coordE_vzb, Complex.mul_conj]
  intro h
  have h2 : (Complex.normSq q.1.2 : ℂ) = (TT : ℂ) := sub_eq_zero.1 h
  have h3 : Complex.normSq q.1.2 = TT := by exact_mod_cast h2
  have h4 : TT < Complex.normSq q.1.2 := q.2.2
  exact (ne_of_gt h4) h3
end Formalism.FourierDecayAlt.P.MAx1.An
