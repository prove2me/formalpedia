-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.supp_kSSs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:05:43.866435+00:00
-- url     : https://prove2.me/submissions/b69c6ea2-95b0-484f-838f-8fe2f13d360c

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_a5.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_mul
import Theorems.hex_17.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSs
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_kcomm
import Theorems.hex_dc.hex_eb.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kc_kap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (m : ℕ) (g : M.Ty P → ℂ) : Supp d.κ (-ee m + 0) (d.κ g * star (d.SS m)) :=
  supp_mul d.κ (supp_kcomm hd (kc_kap hd · g)) (supp_SSs hd m)
end Formalism.FourierDecayAlt.P.NFx4.SX
