-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.term_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:54:23.234062+00:00
-- url     : https://prove2.me/submissions/59a8e649-6ba2-4f9d-be60-39e22ed62227

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_e5.hex_7d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_kap
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_ff.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_kap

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
theorem _root_.solution (i m : ℕ) (σ ρ : M.Ty P) (g h : M.Ty P → ℂ) :
    Pj d.κ σ * (d.κ g * star (d.SS m) * (d.SS i * d.κ h)) * Pj d.κ ρ =
      (g σ * h ρ) • (Pj d.κ σ * (star (d.SS m) * d.SS i) * Pj d.κ ρ) := by
  rw [show Pj d.κ σ * (d.κ g * star (d.SS m) * (d.SS i * d.κ h)) * Pj d.κ ρ =
    (Pj d.κ σ * d.κ g) * (star (d.SS m) * d.SS i) * (d.κ h * Pj d.κ ρ) by simp only [mul_assoc], Pj_kap, kap_Pj]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (h ρ)]
end Formalism.FourierDecayAlt.P.NFx4.SX
