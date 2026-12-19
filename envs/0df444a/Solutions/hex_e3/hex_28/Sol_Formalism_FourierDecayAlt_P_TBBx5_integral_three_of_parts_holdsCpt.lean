-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.integral_three_of_parts_holdsCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:45:56.489232+00:00
-- url     : https://prove2.me/submissions/2a42175a-9563-4cd6-8bdc-7313668cabde

import Lean
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
import Definitions.hex_af.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMainCpt
import Theorems.hex_15.hex_b2.Thm_Formalism_FourierDecayAlt_P_TBBx5_formNonneg_ofCpt
import Theorems.hex_2a.hex_a0.Thm_Formalism_FourierDecayAlt_P_TBBx5_integral_three_at_place_of_partsCpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.TBBx5
namespace _root_.Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution : CurvatureIntegralOfPartsCpt := by
  intro hA hPS hVI hSS hDW hFP Wp Wq _ _ _ _ _ _ P p nn F Y Λ K N Cb hCb hF hnn hgrid
  exact integral_three_at_place_of_partsCpt hA hPS hVI hSS hDW p nn F Y Λ K N Cb hCb (formNonneg_ofCpt hA hFP p) hF hnn hgrid
end _root_.Formalism.FourierDecayAlt.P.TBBx5
end Formalism.FourierDecayAlt.P.TBBx5
