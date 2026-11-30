-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXMT.Sm_ut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:39:47.845488+00:00
-- url     : https://prove2.me/submissions/cd768e63-1d7e-4176-9a9c-62bbd5a658ac

import Definitions.hex_b4.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopCut
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
import Theorems.hex_41.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutEXMT_Wm_ut
import Theorems.hex_83.hex_08.Thm_Formalism_FourierDecayAlt_P_CutEXMT_Sm_eq_inv
import Theorems.hex_ed.hex_ac.Thm_Formalism_FourierDecayAlt_P_C2x2_ut_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
namespace Formalism.FourierDecayAlt.P.CutEXMT
theorem _root_.solution (Z : Matrix (Fin n) (Fin n) ℂ) : Sm Z ∈ C2.UTset n := by
  rw [Sm_eq_inv]; exact C2x2.ut_inv (Wm_ut Z)
end Formalism.FourierDecayAlt.P.CutEXMT
