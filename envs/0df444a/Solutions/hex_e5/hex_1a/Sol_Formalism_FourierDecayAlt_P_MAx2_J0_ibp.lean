-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.ibp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:29.037149+00:00
-- url     : https://prove2.me/submissions/9eab2d32-4828-4f25-a7a2-e2105c104089

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_66.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_ne
import Theorems.hex_b1.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zi
import Theorems.hex_72.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zbi
import Theorems.hex_25.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_int_ext
import Theorems.hex_5e.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zero_near
import Theorems.hex_72.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_z_ne
import Theorems.hex_b7.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zi
import Theorems.hex_cb.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zbi
import Theorems.hex_15.hex_e4.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_wirt_alt
import Theorems.hex_f7.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_wirt_zb
import Theorems.hex_dd.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_th
import Theorems.hex_6b.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_thb
import Theorems.hex_86.hex_fb.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_int_ext
import Theorems.hex_cc.hex_d2.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_integrable_ext_of
import Theorems.hex_71.hex_c7.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_zero_near
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution (hτ : 0 ≤ τ) {h : S τ} {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ q : Qp 0 τ, Complex.normSq q.1.2 - τ ≤ ε → ev h q = 0)
    (b0 : Integrable (ev h) (mu0 0 τ)) (a1 : Integrable (ev (zi * th h)) (mu0 0 τ))
    (a2 : Integrable (ev (zbi * thb h)) (mu0 0 τ)) :
    ∫ q, ev (zi * th h) q ∂mu0 0 τ = 0 ∧ ∫ q, ev (zbi * thb h) q ∂mu0 0 τ = 0 := by
  have hd : ∀ x, DifferentiableAt ℝ (ext h.1) x := fun x => by
    by_cases hx : x ∈ Qset 0 τ
    · exact ext_smooth_diff h.2 x hx
    · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (ev_zero_near hε h0 hx)
  have e1 : ∀ q : Qp 0 τ, ev (zi * th h) q = wirt M.vz (ext h.1) q.1 := fun q => by
    rw [ev_mul, ev_zi hτ, ev_th, inv_mul_cancel_left₀ (z_ne hτ q)]
  have e2 : ∀ q : Qp 0 τ, ev (zbi * thb h) q = wirt M.vzb (ext h.1) q.1 := fun q => by
    rw [ev_mul, ev_zbi hτ, ev_thb, inv_mul_cancel_left₀ ((map_ne_zero _).2 (z_ne hτ q))]
  have key : ∀ (g : S τ) (e : E 0), Integrable (ev g) (mu0 0 τ) →
      (∀ q : Qp 0 τ, ev g q = fderiv ℝ (ext h.1) q.1 e) → ∫ q, ev g q ∂mu0 0 τ = 0 := by
    intro g e hg hge
    have hfe : (fun x => fderiv ℝ (ext h.1) x e) = ext g.1 := by
      funext x
      by_cases hx : x ∈ Qset 0 τ
      · rw [ext_of_mem _ hx]; exact (hge ⟨x, hx⟩).symm
      · rw [(ev_zero_near hε h0 hx).fderiv_eq]; simp [ext, hx]
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E 0)))
      (f := fun _ => (1 : ℂ)) (g := ext h.1) (v := e) (by simp)
      (by simp only [one_mul]; rw [hfe]; exact integrable_ext_of hg)
      (by simp only [one_mul]; exact integrable_ext_of b0) (fun x _ => differentiableAt_const _) (fun x _ => hd x)
    simp only [one_mul] at this
    rw [hfe] at this
    rw [int_ext, this]; simp
  have k1 := key (zi * th h + zbi * thb h) (0, 1) ((a1.add a2).congr (Filter.Eventually.of_forall fun q => rfl)) fun q => by
    rw [ev_add, e1, e2, wirt_alt, wirt_zb]; ring
  have k2 := key (Complex.I • (zi * th h - zbi * thb h)) (Complex.I • ((0, 1) : E 0))
    (((a1.sub a2).const_mul Complex.I).congr (Filter.Eventually.of_forall fun q => rfl)) fun q => by
    rw [ev_smul, ev_sub, e1, e2, wirt_alt, wirt_zb]
    linear_combination (-fderiv ℝ (ext h.1) q.1 (Complex.I • ((0, 1) : E 0))) * Complex.I_mul_I
  simp only [ev_add, ev_smul, ev_sub] at k1 k2
  rw [integral_add a1 a2] at k1
  rw [integral_const_mul, integral_sub a1 a2] at k2
  have k3 := (mul_eq_zero.1 k2).resolve_left Complex.I_ne_zero
  constructor
  · linear_combination (1 / 2 : ℂ) * k1 + (1 / 2 : ℂ) * k3
  · linear_combination (1 / 2 : ℂ) * k1 - (1 / 2 : ℂ) * k3
end Formalism.FourierDecayAlt.P.MAx2.J0
