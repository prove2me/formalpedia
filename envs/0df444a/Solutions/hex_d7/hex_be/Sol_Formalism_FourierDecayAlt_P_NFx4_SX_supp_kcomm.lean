-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.supp_kcomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:43.521642+00:00
-- url     : https://prove2.me/submissions/72f91181-a4d5-445d-b0c4-ea6b65c0d957

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_10.hex_6c.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_comm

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
theorem _root_.solution {X : A} (hX : ∀ f, Commute (d.κ f) X) : Supp d.κ 0 X := supp_comm d.κ hX
end Formalism.FourierDecayAlt.P.NFx4.SX
