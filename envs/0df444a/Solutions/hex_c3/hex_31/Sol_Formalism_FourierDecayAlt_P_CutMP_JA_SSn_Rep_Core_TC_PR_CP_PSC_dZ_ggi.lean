-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.PSC.dZ_ggi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:52:55.929656+00:00
-- url     : https://prove2.me/submissions/b49b93e0-1b86-4499-a3b2-018b47daf02f

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_45.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRAsmPS
import Definitions.hex_a9.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPPSCalc
import Theorems.hex_f6.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_PSC_gg_diff
import Theorems.hex_fb.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_PSC_ggi_diff
import Theorems.hex_c5.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_ne
import Theorems.hex_24.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx2_gg_ne
import Theorems.hex_8b.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx4_gg_ne
import Theorems.hex_4a.hex_86.Thm_Formalism_FourierDecayAlt_P_NFx4_dZ_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.PSC
open Asm
variable {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.PSC
theorem _root_.solution {ζ : ℂ} (h : TT < Complex.normSq ζ) :
    NF.dZ (fun w => (gg TT w)⁻¹) ζ = (-1 : ℂ) * (conj ζ * ((gg TT ζ)⁻¹ * (gg TT ζ)⁻¹)) := by
  have h1 : NF.dZ (fun w => gg TT w * (gg TT w)⁻¹) ζ = 0 := by
    rw [dZ_congr (fun w hw => mul_inv_cancel₀ (gg_ne hw)) h, dZ_const]
  rw [dZ_mul (gg_diff TT ζ) (ggi_diff h), dZ_gg] at h1
  have hs := gg_ne h
  have h2 : NF.dZ (fun w => (gg TT w)⁻¹) ζ = -((gg TT ζ)⁻¹ * ((gg TT ζ)⁻¹ * conj ζ)) := by
    rw [eq_neg_iff_add_eq_zero, ← mul_zero (gg TT ζ)⁻¹, ← h1, mul_add, inv_mul_cancel_left₀ hs]
  rw [h2]
  ring
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.PSC
