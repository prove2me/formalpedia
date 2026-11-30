-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.hMat_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:39:25.247835+00:00
-- url     : https://prove2.me/submissions/ca863a67-ed0e-4f06-9afb-98d30590d68c

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_cf.hex_f8.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_hMat_rev
import Theorems.hex_71.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_symmetricScalarBlockMatrix_one_zero
import Theorems.hex_52.hex_af.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_hMat_one_one
import Theorems.hex_4d.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_hMat_sigQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution (n : ℕ) (t c : ℂ) : U.hMat (σB n) (dB n t c) = G.ptBlock n t c := by
  unfold σB dB
  rw [Fub.hMat_sigQ, hMat_rev, hMat_one_one, symmetricScalarBlockMatrix_one_zero]
  rfl
end Formalism.FourierDecayAlt.P.PBJ.Om
