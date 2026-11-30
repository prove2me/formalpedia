-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.muPi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:09.060017+00:00
-- url     : https://prove2.me/submissions/4fe386fb-3d03-42a2-badd-0215d4041221

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_98.hex_c7.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_pi_const_smul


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
theorem _root_.solution (β : ℂ) (ι : Type) [Fintype ι] :
    G.muPi β ι = (Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ Fintype.card ι) • (volume : Measure (ι → ℂ)) := by
  unfold G.muPi G.mu
  rw [Dx2.SL.pi_const_smul, volume_pi]
end Formalism.FourierDecayAlt.P.PBJ.Om
