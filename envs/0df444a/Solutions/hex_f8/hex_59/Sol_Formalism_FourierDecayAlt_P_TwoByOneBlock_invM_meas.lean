-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TwoByOneBlock.invM_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T16:55:22.551338+00:00
-- url     : https://prove2.me/submissions/47554611-7bf9-4673-abec-dc161a33be8e

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Theorems.hex_36.hex_e4.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_detF_cont
import Theorems.hex_b8.hex_30.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_adjF_cont
import Theorems.hex_0a.hex_ee.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_invM_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TwoByOneBlock
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TwoByOneBlock
theorem _root_.solution : Measurable (invM : Mt k r → Mt k r) := by
  rw [invM_smul]; exact detF_cont.measurable.inv.smul adjF_cont.measurable
end Formalism.FourierDecayAlt.P.TwoByOneBlock
