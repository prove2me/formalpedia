-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.euler_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:11:12.146558+00:00
-- url     : https://prove2.me/submissions/f1d458c8-16cf-4438-b79d-5f2aecd7c72d

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_b5.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_psi_smooth
import Theorems.hex_ca.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_Phi
import Theorems.hex_6e.hex_da.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_GQ_unit
import Theorems.hex_30.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_inverse
import Theorems.hex_4b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_An_WL_apply
import Theorems.hex_e7.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_An_eulerQ_apply
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_congr
import Theorems.hex_60.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_eq
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_67.hex_c1.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_wirt_eq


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
theorem _root_.solution {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) (n : ℕ) (v : M.Var P.r) :
    eulerQ v (Phi P φ n) = Phi P φ (n + 1) * kapG P v := by
  apply Subtype.ext; funext x
  have hG : HasFDerivAt (Gr P) (fderiv ℝ (Gr P) x.1) x.1 :=
    ((Gr_smooth P).differentiable (by simp [sm]) x.1).hasFDerivAt
  have hψ : HasDerivAt (iteratedDeriv n (fun u => φ (Real.exp u)))
      (iteratedDeriv (n + 1) (fun u => φ (Real.exp u)) (Real.log (Gr P x.1))) (Real.log (Gr P x.1)) := by
    rw [iteratedDeriv_succ]
    exact (((psi_smooth hφ n).differentiable (by simp [sm])) _).hasDerivAt
  have h1 := (hψ.comp _ (Real.hasDerivAt_log (Gq_pos P x).ne')).comp_hasFDerivAt x.1 hG
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x.1 h1
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp x.1 hG
  have e1 : ext (Phi P φ n : Qp P.r P.TT → ℂ) =ᶠ[nhds x.1]
      (Complex.ofRealCLM ∘ ((iteratedDeriv n (fun u => φ (Real.exp u))) ∘ Real.log) ∘ Gr P) := by
    filter_upwards [(Qset_open _ _).mem_nhds x.2] with y hy
    rw [ext_of_mem _ hy]
    exact ev_Phi P hφ n ⟨y, hy⟩
  have e2 : ext (GQ P : Qp P.r P.TT → ℂ) =ᶠ[nhds x.1] (Complex.ofRealCLM ∘ Gr P) := by
    filter_upwards [(Qset_open _ _).mem_nhds x.2] with y hy
    rw [ext_of_mem _ hy]; rfl
  have hk : ((kapG P v : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) x =
      coordE v x.1 * wirt v (ext (GQ P : Qp P.r P.TT → ℂ)) x.1 * ((Gr P x.1 : ℝ) : ℂ)⁻¹ := by
    show ((eulerQ v (GQ P) : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) x *
      ((Ring.inverse (GQ P) : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) x = _
    rw [ev_inverse P _ (GQ_unit P), eulerQ_apply]; rfl
  show ((eulerQ v (Phi P φ n) : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) x =
    (Phi P φ (n + 1) : Qp P.r P.TT → ℂ) x * ((kapG P v : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) x
  rw [hk, eulerQ_apply, wirt_congr v e1, wirt_congr v e2, wirt_eq, wirt_eq]
  simp only []
  rw [h2.fderiv, h3.fderiv]
  have e3 := ev_Phi P hφ (n + 1) x
  simp only [evQ] at e3
  rw [e3]
  simp only [WL_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hGx : ((Gr P x.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Gq_pos P x).ne'
  have hGG : Gq P x = Gr P x.1 := rfl
  unfold LE.ld
  rw [hGG]
  field_simp
end Formalism.FourierDecayAlt.P.MAx2.Jet
