-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.actual_zeta_smooth_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:45:58.191237+00:00
-- url     : https://prove2.me/submissions/b7e061ec-ede1-4bf3-a6f8-9ca047977094

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_6d.hex_6a.Thm_Formalism_FourierDecayAlt_P_NFx4_TT_eq
import Theorems.hex_a1.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx4_actual_zeta_smooth
import Theorems.hex_92.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx7_TT_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.NF.ActualZetaSmooth := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' hP X f hf W W₁ W₂ hW hW₁ hW₂ Y
  rw [← TT_eq hP] at hf
  exact actual_zeta_smooth X hf hW hW₁ hW₂ Y
end Formalism.FourierDecayAlt.P
