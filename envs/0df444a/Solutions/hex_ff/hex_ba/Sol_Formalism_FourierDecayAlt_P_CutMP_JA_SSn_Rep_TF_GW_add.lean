-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.GW_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:30:01.343343+00:00
-- url     : https://prove2.me/submissions/115b99cb-b922-4098-b3cd-2a2ab8cbdd5a

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_c5.hex_b7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_hpart1_add
import Theorems.hex_ad.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_hpart2_add
import Theorems.hex_07.hex_85.Thm_Formalism_FourierDecayAlt_P_JFxE_lie_add
import Theorems.hex_86.hex_ab.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_hpart1_add
import Theorems.hex_5e.hex_fe.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_hpart2_add
import Theorems.hex_74.hex_22.Thm_Formalism_FourierDecayAlt_P_LieListProducts_lie_add
import Theorems.hex_1e.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx5_lie_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {Z Z' : B.Mat k r} (h : GW k r z Z) (h' : GW k r z Z') :
    GW k r z (Z + Z') := by
  refine ⟨?_, ?_⟩
  · rw [hpart1_add]; exact P.LieBracketMultiplication.lie_add h.1 h'.1
  · rw [hpart2_add]; exact P.LieBracketMultiplication.lie_add h.2 h'.2
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
