-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.Pj_kkZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:25.138072+00:00
-- url     : https://prove2.me/submissions/90191e65-0c55-451e-9494-c6a920947523

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_e5.hex_7d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_kap
import Theorems.hex_ff.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_kap
import Theorems.hex_71.hex_9d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_Z_Pj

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
theorem _root_.solution {Z : A} (hZ : ∀ f, Commute (d.κ f) Z) (f g : M.Ty P → ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.κ f * d.κ g * Z) * Pj d.κ ρ = (f ρ * g ρ) • (Z * Pj d.κ ρ) := by
  rw [show Pj d.κ ρ * (d.κ f * d.κ g * Z) * Pj d.κ ρ = Pj d.κ ρ * d.κ f * d.κ g * Z * Pj d.κ ρ by simp only [mul_assoc],
    Pj_kap, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, Pj_kap, smul_mul_assoc, smul_mul_assoc, smul_smul,
    Pj_Z_Pj hd hZ]
end Formalism.FourierDecayAlt.P.NFx4.SX
