-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.kcomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:23.563445+00:00
-- url     : https://prove2.me/submissions/bd297b85-ee52-4c52-a858-a7d816695519

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_89.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sep
import Theorems.hex_55.hex_a9.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_comm_of_sep
import Theorems.hex_96.hex_1b.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_dZ_smooth
import Theorems.hex_4a.hex_f7.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_dZb_smooth
import Theorems.hex_97.hex_6a.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_isOpen_U
import Theorems.hex_e8.hex_70.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_mul
import Theorems.hex_48.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_one
import Theorems.hex_16.hex_d3.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_mkP
import Theorems.hex_9c.hex_c5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_diagonal
import Theorems.hex_20.hex_27.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fn_comm
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_57.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx7_fn_comm
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (hMZ : NF.MulZExists) (hAZ : NF.ActualZetaSmooth)
    {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)}
    {π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)}
    (hPl : Q.IsPlace P z z' π π') (X : Q.ActualOps P.k P.r z z' π π')
    (d : Q.NFData P (Q.Pr (Q.RadSp P.k P.r z z' π π')))
    (hL : Q.IsActualLevel X d.L) (hQQ : ∀ Y, X.QQ Y = d.QQ Y)
    (g : ℂ → ℂ) (hg : ContDiffOn ℝ ∞ g {ζ | P.TT < Complex.normSq ζ})
    (V : Module.End ℂ (Q.RadSp P.k P.r z z' π π')) (hV : NF.IsMulZ V g) (h : M.Ty P → ℂ) :
    Commute (d.κ h).1 V := by
  obtain ⟨V₁, hV₁⟩ := hMZ Wp Wq P z z' π π' hPl (NF.dZ g) (dZ_smooth (isOpen_U _) hg)
  obtain ⟨V₂, hV₂⟩ := hMZ Wp Wq P z z' π π' hPl (NF.dZb g) (dZb_smooth (isOpen_U _) hg)
  have ht : ∀ Y, X.t Y 1 1 * V = V * X.t Y 1 1 := fun Y =>
    (hAZ Wp Wq P z z' π π' hPl X g hg V V₁ V₂ hV hV₁ hV₂ Y).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGG, hGGi, -⟩ := hL
  have hGiG : X.fn 5 * X.fn 4 = 1 := by
    have e : (d.L.GGi * d.L.GG).1 = (1 : Q.Pr (Q.RadSp P.k P.r z z' π π')).1 := by rw [d.L.GGi_GG]
    rw [fst_mul, hGGi, hGG, fst_mkP, fst_mkP, fst_one] at e
    exact e
  have hx : ∀ Y, (d.κ (fun ρ => M.xC P ρ Y)).1 = X.fn 5 * X.t Y 1 1 := by
    intro Y
    have e1 : X.t Y 1 1 = (d.QQ Y 1 1).1 := by rw [← hQQ Y]; rfl
    rw [e1, normal_form_diagonal, fst_mul, hGG, fst_mkP, ← mul_assoc, hGiG, one_mul]
    rfl
  have key := comm_of_sep ((fstA _).comp d.κ) V (fun Y ρ => M.xC P ρ Y) (fun ρ σ hh => sep P hPl.1 hh)
    (fun Y => by
      show Commute (d.κ (fun ρ => M.xC P ρ Y)).1 V
      rw [hx Y]
      exact Commute.mul_left (fn_comm X V g hV 5) (ht Y)) h
  exact key
end Formalism.FourierDecayAlt.P.NFx4.NO
