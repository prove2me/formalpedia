-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B2x9.xi_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T16:30:51.355966+00:00
-- url     : https://prove2.me/submissions/ef0bda6a-8139-4e7c-95cd-554001d07b70

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Theorems.hex_32.hex_1b.Thm_Formalism_FourierDecayAlt_P_B2x9_e0_eq
import Theorems.hex_ac.hex_33.Thm_Formalism_FourierDecayAlt_P_B2x9_dual_base_vector_eq_single
import Theorems.hex_43.hex_ec.Thm_Formalism_FourierDecayAlt_P_B2x9_liftVec_last
import Theorems.hex_69.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x9_first_ne_last
import Theorems.hex_c5.hex_47.Thm_Formalism_FourierDecayAlt_P_B2x4_liftVec_last
import Theorems.hex_b5.hex_76.Thm_Formalism_FourierDecayAlt_P_B2x5_dual_base_vector_eq_single
import Theorems.hex_dc.hex_d5.Thm_Formalism_FourierDecayAlt_P_B2x5_e0_eq
import Theorems.hex_12.hex_0f.Thm_Formalism_FourierDecayAlt_P_B2x8_dual_base_vector_eq_single
import Theorems.hex_ff.hex_22.Thm_Formalism_FourierDecayAlt_P_B2x8_e0_eq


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x9
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r' : ℕ}
namespace Formalism.FourierDecayAlt.P.B2x9
theorem _root_.solution (p : ℂ × HPar k r') : xi k r' p (iL k r') = p.1 := by
  simp [xi, dual_base_vector_eq_single, e0_eq, liftVec_last, Pi.single_apply, (first_ne_last (k := k) (r' := r')).symm]
end Formalism.FourierDecayAlt.P.B2x9
