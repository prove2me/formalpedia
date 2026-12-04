-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.det_hMat_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:45:26.52325+00:00
-- url     : https://prove2.me/submissions/8a27a5fb-1840-446f-92f2-3c58a4117178

import Definitions.hex_df.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOf
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_4b.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsCompactCutoffCoefficient
import Theorems.hex_da.hex_7e.Thm_Formalism_FourierDecayAlt_P_Dx1_monomialMatrix_eq_hMat
import Theorems.hex_30.hex_ed.Thm_Formalism_FourierDecayAlt_P_Dx1_ptMat_monoP
import Theorems.hex_92.hex_a8.Thm_Formalism_FourierDecayAlt_P_Dx1_ptPerm_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
variable {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (h : C.LPt) :
    (U.hMat (D.ptPerm h) (D.ptDiag h)).det = (D.ptMatN h (D.ptSize h)).det := by
  rw [← Formalism.FourierDecayAlt.P.Dx1.monomialMatrix_eq_hMat _ _ (Formalism.FourierDecayAlt.P.Dx1.ptPerm_invol h), ← Formalism.FourierDecayAlt.P.Dx1.ptMat_monoP]
  rfl
end Formalism.FourierDecayAlt.P.PBI
