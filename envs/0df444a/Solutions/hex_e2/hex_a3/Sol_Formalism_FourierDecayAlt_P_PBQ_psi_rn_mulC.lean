-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.psi_rn_mulC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:15:23.422318+00:00
-- url     : https://prove2.me/submissions/175a4596-dc84-4dd0-a4e4-91028c0bd51c

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_99.hex_bf.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_inWb_liftVec
import Theorems.hex_b6.hex_c3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rn_nset
import Theorems.hex_c6.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBG_psi_mul_nset
import Theorems.hex_60.hex_fc.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_rn_mul
import Theorems.hex_f6.hex_63.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_nset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsS
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC2
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution (z : Fin (2 * ρ + k + 1) → ℂ) (hz : inWb k ρ z) (x y : U.RC k p ρ) :
    psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ (StabilizerDisintegration.HC.mulC x y)) =
      psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ x) * psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ y) := by
  rw [← StabilizerDisintegration.HC.rn_mul]
  exact PBG.psi_mul_nset _ (LeftFubiniLemmas.inWb_liftVec hz) _ (LeftFubiniLemmas.rn_nset x) (LeftFubiniLemmas.rn_nset y)
end Formalism.FourierDecayAlt.P.PBQ
