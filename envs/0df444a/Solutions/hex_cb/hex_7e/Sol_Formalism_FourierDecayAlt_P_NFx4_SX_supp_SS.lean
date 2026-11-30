-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.supp_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:34:59.360054+00:00
-- url     : https://prove2.me/submissions/e65ae783-3cca-4974-9865-3d2f46563ac1

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_5b.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_of_up
import Theorems.hex_45.hex_b5.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_P_SS_P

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
theorem _root_.solution (l : ℕ) : Supp d.κ (ee l) (d.SS l) := by
  intro ρ σ h; rw [P_SS_P hd, if_neg]; exact fun h' => h (off_of_up h')
end Formalism.FourierDecayAlt.P.NFx4.SX
