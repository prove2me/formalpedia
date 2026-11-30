-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBN.liftM_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:46:04.044793+00:00
-- url     : https://prove2.me/submissions/6ce0a176-bd87-4977-8bc7-71b9a0f89be3

import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_2b.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniRightIntegral
import Theorems.hex_29.hex_a9.Thm_Formalism_FourierDecayAlt_P_PBF_liftRingHom_apply_eq_liftM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBF
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {n r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBN
theorem _root_.solution (M N : SlopeTestRemainingChoices (Fin n) A) : liftM (M - N) = liftM M - liftM N := by
  rw [← liftRingHom_apply_eq_liftM, map_sub, liftRingHom_apply_eq_liftM, liftRingHom_apply_eq_liftM]
end Formalism.FourierDecayAlt.P.PBN
