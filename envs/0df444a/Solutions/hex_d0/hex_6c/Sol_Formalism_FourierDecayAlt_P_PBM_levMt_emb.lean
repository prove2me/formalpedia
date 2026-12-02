-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.levMt_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:12:47.873175+00:00
-- url     : https://prove2.me/submissions/19da1656-870d-460c-a247-c45c2df50e08

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_a3.hex_93.Thm_Formalism_FourierDecayAlt_P_PBM_midMt_levMt
import Theorems.hex_95.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBM_levMt_cont
import Theorems.hex_6a.hex_5a.Thm_Formalism_FourierDecayAlt_P_PBM_midMt_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) : MeasurableEmbedding (levMt (k := k) o ρ h) :=
  (Function.LeftInverse.isClosedEmbedding (midMt_levMt o ρ h) (midMt_cont o ρ h) (levMt_cont o ρ h)).measurableEmbedding
end Formalism.FourierDecayAlt.P.PBM
