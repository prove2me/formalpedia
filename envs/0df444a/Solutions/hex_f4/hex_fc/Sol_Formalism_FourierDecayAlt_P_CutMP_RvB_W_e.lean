-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RvB.W_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:25:11.300207+00:00
-- url     : https://prove2.me/submissions/4ea21881-15dd-45fa-a13b-b1b78bc70779

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_d5.hex_c7.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_wl_e
import Theorems.hex_bf.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_wc_list
import Theorems.hex_49.hex_c1.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_wc_nodup
import Theorems.hex_70.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_wc_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RvB
theorem _root_.solution (c : Fin r → ℂ) (a : Fin r) :
    Q.wCell k r (Fin.last r) c *ᵥ bvec (eI k r a) = c a • bvec (esI k r a) := by
  rw [wc_list, wl_e c _ wc_nodup, if_pos (wc_mem a)]
end Formalism.FourierDecayAlt.P.CutMP.RvB
