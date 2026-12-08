-- Prove2me | solution 1 for P2M_Formalism_L2_KerInert_AlgGrP_U_thZero_algEnt__44ed42e272d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:41:16.323878+00:00
-- url     : https://prove2.me/submissions/2ba6be3b-046d-406e-80e3-c86e7f87eeb4

import Definitions.hex_19.hex_61.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgGr
import Definitions.hex_a8.hex_5a.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1S
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Definitions.hex_c4.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInVarEqZero
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_0d.hex_d3.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_CoeffSubstLgFOfDegreeOne
import Definitions.hex_d6.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_JetsInOfOneVariable
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_e3.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_FrobeniusExtensionOnInclusion
import Definitions.hex_3a.hex_45.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_DegreeLeOfCoeffProdNe
import Theorems.hex_87.hex_74.Thm_Formalism_L2_KerInert_AlgGrP_tors_of_torsPrime
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_8b.hex_b1.Thm_Formalism_L2_KerInert_AlgP_U_thZero_unc
import Theorems.hex_6a.hex_94.Thm_Formalism_L2_KerInert_AlgP_analyticOnNhd_sel
import Theorems.hex_57.hex_dd.Thm_Formalism_L2_KerInert_AlgP_analytic_of_unc
import Theorems.hex_85.hex_f4.Thm_Formalism_L2_KerInert_AlgP_coefInMv_prod
import Theorems.hex_cb.hex_1f.Thm_Formalism_L2_KerInert_AlgP_coefInMv_sel
import Theorems.hex_97.hex_92.Thm_Formalism_L2_KerInert_AlgP_taylor_mem_of
import Theorems.hex_50.hex_ab.Thm_Formalism_L2_KerInert_AlgP_trM_analytic
import Theorems.hex_0e.hex_5b.Thm_Formalism_L2_Ker_Base_stdOK
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv)
open Formalism.L2.KerInert.AlgGrP
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.KerInert.AlgGrP
theorem _root_.solution (h : ThMMTransAlgPrime) (B : Ker.Base D cc δ) (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc)
    (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hin : jacobiSym (-(D.host.d : ℤ)) p = -1) (N N' : ℕ) (s : Formalism.MainNotions.TaylorLogMetric.VC D N N')
    (hs : Formalism.MainNotions.TaylorLogMetric.TorsPrime D p (Formalism.MainNotions.TaylorLogMetric.La D B.tor (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N')) s) :
    AlgEnt D (Formalism.MainNotions.TaylorLogMetric.U D B.tor s (B.thZero N N')) := by
  have hS : B.StdOK := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO.stdOK B hcc hδ
  have hQ : ∀ b : Fin N' × Fin N, CoefInMv (trM B (fun τ => s τ b.1 b.2) B.thMM) Formalism.MainNotions.TaylorLogMetric.Qbar := by
    intro b
    obtain ⟨m, hm, hpm, hms⟩ := tors_of_torsPrime B s hs b
    exact h D cc δ B hcc hδ p hp5 hin _ m hm hpm hms
  have h' := AlgP.coefInMv_prod
    (fun (b : Fin N' × Fin N) (w : D.what₂.Tau × Fin N' × Fin N → ℂ) => trM B (fun τ => s τ b.1 b.2) B.thMM (fun t => w (t, b)))
    (fun b => AlgP.analyticOnNhd_sel _ (AlgP.trM_analytic B hS _) (fun t => (t, b))) Formalism.MainNotions.TaylorLogMetric.Qbar
    (fun b => AlgP.coefInMv_sel _ (AlgP.trM_analytic B hS _) (fun t => (t, b)) _ (hQ b))
  rw [← AlgP.U_thZero_unc] at h'
  exact ⟨AlgP.analytic_of_unc _ h'.2, fun α => AlgP.taylor_mem_of D N N' _ h'.2 _ h'.1 α⟩
end Formalism.L2.KerInert.AlgGrP
