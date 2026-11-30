-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.isProbabilityMeasure_rank_one_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:05.527275+00:00
-- url     : https://prove2.me/submissions/f6e774a6-074e-47e1-a1e5-9429318864fc

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_1e.hex_05.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_probE
import Theorems.hex_c6.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_probT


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
theorem _root_.solution : IsProbabilityMeasure (volume : Measure (U.XiH 1 0 (1 : Equiv.Perm (Fin 1)))) := by
  have h1 := Dx2.SL.probT 1
  have h2 : IsProbabilityMeasure (volume : Measure (U.LW (1 : Equiv.Perm (Fin 1)) → ℂ)) := probE
  have h3 : IsProbabilityMeasure (volume : Measure (G.UT 1 → ℂ)) := probE
  have h4 : IsProbabilityMeasure (volume : Measure ((U.LW (1 : Equiv.Perm (Fin 1)) → ℂ) × (G.UT 1 → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance
end Formalism.FourierDecayAlt.P.PBJ.Om
