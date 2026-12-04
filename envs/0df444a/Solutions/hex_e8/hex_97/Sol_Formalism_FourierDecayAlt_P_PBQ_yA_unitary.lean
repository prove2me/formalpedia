-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.yA_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:15:31.683024+00:00
-- url     : https://prove2.me/submissions/852da897-bfd9-4e8d-aaef-bd2ab2f09a80

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_2e.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBQ_yA_eq
import Theorems.hex_21.hex_14.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_inv
import Theorems.hex_ff.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_mul
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul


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
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Bj : B.RealPlaceData k ρ Wp Wq}
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution {q : Mt k ρ × Mt k ρ}
    (hq : (Matrix.of q.1 : B.Mat k ρ) ∈ UWset k ρ Bj.z ∧ (Matrix.of q.2 : B.Mat k ρ) ∈ Nset k ρ) :
    (yA q)ᴴ * Hpk k ρ * yA q = Hpk k ρ := by
  rw [yA_eq hq]
  exact Formalism.QuantumDeterminants.WeylGroupFacts.uh_mul (Formalism.QuantumDeterminants.WeylGroupFacts.uh_inv hq.1.1) (Formalism.QuantumDeterminants.WeylGroupFacts.uh_inv hq.2.1)
end Formalism.FourierDecayAlt.P.PBQ
