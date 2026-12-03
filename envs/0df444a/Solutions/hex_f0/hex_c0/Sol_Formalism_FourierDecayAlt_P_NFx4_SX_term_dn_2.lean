-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.term_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:06:00.504214+00:00
-- url     : https://prove2.me/submissions/b199248f-9d0a-45e2-9f24-47ac8f7d9e4f

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_5b.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_of_up
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_02.hex_39.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_neg
import Theorems.hex_17.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSs
import Theorems.hex_3a.hex_36.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_single
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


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
theorem _root_.solution {i m : ℕ} {τ ρ : M.Ty P} (hτ : M.Up P m τ ρ) (σ : M.Ty P) (g h : M.Ty P → ℂ) :
    Pj d.κ σ * (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ =
      (g τ * h τ) • (Pj d.κ σ * (d.SS i * star (d.SS m)) * Pj d.κ ρ) := by
  have hs : star (d.SS m) * Pj d.κ ρ = Pj d.κ τ * star (d.SS m) * Pj d.κ ρ :=
    left_single hd (supp_SSs hd m) (off_neg (off_of_up hτ))
  have e : Pj d.κ σ * (d.SS i * d.κ g * (d.κ h * star (d.SS m))) * Pj d.κ ρ =
      Pj d.κ σ * d.SS i * (d.κ g * d.κ h * (star (d.SS m) * Pj d.κ ρ)) := by simp only [mul_assoc]
  rw [e, hs, ← map_mul, show d.κ (g * h) * (Pj d.κ τ * star (d.SS m) * Pj d.κ ρ) =
    d.κ (g * h) * Pj d.κ τ * star (d.SS m) * Pj d.κ ρ by simp only [mul_assoc], kap_Pj, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm]
  simp only [Pi.mul_apply]
  congr 1
  rw [show Pj d.κ τ * star (d.SS m) * Pj d.κ ρ = star (d.SS m) * Pj d.κ ρ from hs.symm]
  simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.NFx4.SX
