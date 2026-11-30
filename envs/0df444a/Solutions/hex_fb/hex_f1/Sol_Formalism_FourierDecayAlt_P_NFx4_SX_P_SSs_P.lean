-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.P_SSs_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:01:42.921065+00:00
-- url     : https://prove2.me/submissions/2c1dd992-3117-405a-93aa-2567cbeb5d63

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_10.hex_eb.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_star
import Theorems.hex_18.hex_3c.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_star
import Theorems.hex_45.hex_b5.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_P_SS_P
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
theorem _root_.solution (l : ℕ) (σ ρ : M.Ty P) :
    Pj d.κ σ * star (d.SS l) * Pj d.κ ρ = if M.Up P l σ ρ then Pj d.κ σ * star (d.SS l) else 0 := by
  have := congrArg star (P_SS_P hd l ρ σ)
  simp only [star_mul, Pj_star hd, ← mul_assoc] at this
  rw [this]; split_ifs <;> simp [star_mul, Pj_star hd]
end Formalism.FourierDecayAlt.P.NFx4.SX
