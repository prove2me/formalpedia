-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.ibp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:03:33.69977+00:00
-- url     : https://prove2.me/submissions/cf4d97c5-33c7-45bd-a898-2db35d77d161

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
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_89.hex_27.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_bd_zi
import Theorems.hex_21.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_bd_zbi
import Theorems.hex_25.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_int_ext
import Theorems.hex_d1.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_integrable_ext
import Theorems.hex_fc.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_integrable_ev
import Theorems.hex_5e.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_zero_near
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution (hτ : 1 ≤ τ) {h : S τ} {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ q : Qp 0 τ, Complex.normSq q.1.2 - τ ≤ ε → ev h q = 0)
    (b0 : Bd (-3) h) (b1 : Bd (-3) (th h)) (b2 : Bd (-3) (thb h)) :
    ∫ q, ev (zi * th h) q ∂mu0 0 τ = 0 ∧ ∫ q, ev (zbi * thb h) q ∂mu0 0 τ = 0 := by
  have hd : ∀ x, DifferentiableAt ℝ (ext h.1) x := fun x => by
    by_cases hx : x ∈ Qset 0 τ
    · exact ext_smooth_diff h.2 x hx
    · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (ev_zero_near hε h0 hx)
  have a1 : Bd (-3) (zi * th h) := (Bd.mul hτ (bd_zi hτ) b1).mono hτ (by norm_num)
  have a2 : Bd (-3) (zbi * thb h) := (Bd.mul hτ (bd_zbi hτ) b2).mono hτ (by norm_num)
  have e1 : ∀ q : Qp 0 τ, ev (zi * th h) q = wirt M.vz (ext h.1) q.1 := fun q => by
    rw [ev_mul, ev_zi hτ, ev_th, inv_mul_cancel_left₀ (z_ne hτ q)]
  have e2 : ∀ q : Qp 0 τ, ev (zbi * thb h) q = wirt M.vzb (ext h.1) q.1 := fun q => by
    rw [ev_mul, ev_zbi hτ, ev_thb, inv_mul_cancel_left₀ ((map_ne_zero _).2 (z_ne hτ q))]
  have key : ∀ (g : S τ) (e : E 0), Bd (-3) g → (∀ q : Qp 0 τ, ev g q = fderiv ℝ (ext h.1) q.1 e) →
      ∫ q, ev g q ∂mu0 0 τ = 0 := by
    intro g e hg hge
    have hfe : (fun x => fderiv ℝ (ext h.1) x e) = ext g.1 := by
      funext x
      by_cases hx : x ∈ Qset 0 τ
      · rw [ext_of_mem _ hx]; exact (hge ⟨x, hx⟩).symm
      · rw [(ev_zero_near hε h0 hx).fderiv_eq]; simp [ext, hx]
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E 0)))
      (f := fun _ => (1 : ℂ)) (g := ext h.1) (v := e) (by simp)
      (by simp only [one_mul]; rw [hfe]; exact integrable_ext hτ hg)
      (by simp only [one_mul]; exact integrable_ext hτ b0) (fun x _ => differentiableAt_const _) (fun x _ => hd x)
    simp only [one_mul] at this
    rw [hfe] at this
    rw [int_ext, this]; simp
  have k1 := key (zi * th h + zbi * thb h) (0, 1) (a1.add a2) fun q => by
    rw [ev_add, e1, e2, wirt_alt, wirt_zb]; ring
  have k2 := key (Complex.I • (zi * th h - zbi * thb h)) (Complex.I • ((0, 1) : E 0)) ((a1.sub a2).smul _) fun q => by
    rw [ev_smul, ev_sub, e1, e2, wirt_alt, wirt_zb]
    linear_combination (-fderiv ℝ (ext h.1) q.1 (Complex.I • ((0, 1) : E 0))) * Complex.I_mul_I
  simp only [ev_add, ev_smul, ev_sub] at k1 k2
  rw [integral_add (integrable_ev hτ a1) (integrable_ev hτ a2)] at k1
  rw [integral_const_mul, integral_sub (integrable_ev hτ a1) (integrable_ev hτ a2)] at k2
  have k3 := (mul_eq_zero.1 k2).resolve_left Complex.I_ne_zero
  constructor
  · linear_combination (1 / 2 : ℂ) * k1 + (1 / 2 : ℂ) * k3
  · linear_combination (1 / 2 : ℂ) * k1 - (1 / 2 : ℂ) * k3
end Formalism.FourierDecayAlt.P.MAx2.R2
