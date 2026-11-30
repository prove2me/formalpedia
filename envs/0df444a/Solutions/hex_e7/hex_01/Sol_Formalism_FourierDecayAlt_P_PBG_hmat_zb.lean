-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.hmat_zb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:41.632815+00:00
-- url     : https://prove2.me/submissions/0ec814ed-2045-43fd-a923-4b911e754eb6

import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_6e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_LyQminorLeft
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_6d.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothLevOfLoc
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_35.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_entry
import Theorems.hex_2c.hex_b0.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_isLocPt_head
import Theorems.hex_4e.hex_02.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_partner_append
import Theorems.hex_ac.hex_1b.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_ptSize_append
import Theorems.hex_e5.hex_c3.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_scal_append
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_6f.hex_f0.Thm_Formalism_FourierDecayAlt_P_ptPerm_spec
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] NFOne.sg_val
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (h : C.LPt) (s : ℕ) (τ : ℂ) (hl : D.IsLocPt (h ++ [(s, τ)]) (D.ptSize (h ++ [(s, τ)])))
    (a' q : ℕ) (ha' : a' < D.ptSize (h ++ [(s, τ)])) (hq : q < D.ptSize (h ++ [(s, τ)])) :
    U.hMat (D.ptPerm (h ++ [(s, τ)])) (D.ptDiag (h ++ [(s, τ)])) ⟨a', ha'⟩ ⟨q, hq⟩ =
      C3.Zb (D.ptSize h) s (U.hMat (D.ptPerm h) (D.ptDiag h)) τ a' q := by
  have hP := Formalism.FourierDecayAlt.P.Dx2.SL.ptSize_append h s τ
  have hlh := Formalism.FourierDecayAlt.P.Dx2.SL.isLocPt_head hl
  have hspec := (Formalism.FourierDecayAlt.P.ptPerm_spec _ _ hl).1
  have hspech := (Formalism.FourierDecayAlt.P.ptPerm_spec _ _ hlh).1
  have entry : ∀ {p : ℕ} (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (x y : Fin p),
      U.hMat σ d x y = if σ x = y then d y else 0 := by
    intro p σ d x y
    simp only [U.hMat, Matrix.mul_diagonal, U.wP, Matrix.of_apply]
    split_ifs <;> simp
  rw [entry]
  have hpa : ((D.ptPerm (h ++ [(s, τ)]) ⟨a', ha'⟩ : Fin _) : ℕ) =
      if a' < D.ptSize h then D.ptPartner h a' else D.ptSize h + (s - 1 - (a' - D.ptSize h)) := by
    rw [hspec ⟨a', ha'⟩]
    exact Formalism.FourierDecayAlt.P.Dx2.SL.partner_append s τ h a' (by omega)
  have hdq : D.ptDiag (h ++ [(s, τ)]) ⟨q, hq⟩ = if q < D.ptSize h then D.ptScal h q else τ := by
    simp only [D.ptDiag]
    exact Formalism.FourierDecayAlt.P.Dx2.SL.scal_append s τ h q (by omega)
  have heq : (D.ptPerm (h ++ [(s, τ)]) ⟨a', ha'⟩ = ⟨q, hq⟩) ↔
      ((D.ptPerm (h ++ [(s, τ)]) ⟨a', ha'⟩ : Fin _) : ℕ) = q := by
    constructor
    · intro e; rw [e]
    · intro e; exact Fin.ext e
  unfold C3.Zb
  by_cases h1 : a' < D.ptSize h
  · rw [dif_pos h1]
    have hpart : D.ptPartner h a' < D.ptSize h := by
      rw [← hspech ⟨a', h1⟩]; exact (D.ptPerm h ⟨a', h1⟩).isLt
    by_cases h2 : q < D.ptSize h
    · rw [dif_pos h2, entry]
      have heqh : (D.ptPerm h ⟨a', h1⟩ = ⟨q, h2⟩) ↔ D.ptPartner h a' = q := by
        rw [← hspech ⟨a', h1⟩]
        constructor
        · intro e; rw [e]
        · intro e; exact Fin.ext e
      by_cases h3 : D.ptPartner h a' = q
      · rw [if_pos (heq.2 (by rw [hpa, if_pos h1]; exact h3)), if_pos (heqh.2 h3), hdq, if_pos h2]
        rfl
      · rw [if_neg (fun e => h3 (by rw [heq] at e; rw [hpa, if_pos h1] at e; exact e)),
          if_neg (fun e => h3 (heqh.1 e))]
    · rw [dif_neg h2, if_neg]
      intro e
      rw [heq, hpa, if_pos h1] at e
      omega
  · rw [dif_neg h1]
    by_cases h3 : D.ptSize h ≤ q ∧ a' < D.ptSize h + s ∧ q < D.ptSize h + s ∧
        (a' - D.ptSize h) + (q - D.ptSize h) + 1 = s
    · rw [if_pos h3, if_pos (heq.2 (by rw [hpa, if_neg h1]; omega)), hdq, if_neg (by omega)]
    · rw [if_neg h3, if_neg]
      intro e
      rw [heq, hpa, if_neg h1] at e
      apply h3
      omega
end Formalism.FourierDecayAlt.P.PBG
