-- Prove2me | solution 1 for GlobalTheory.VacSchurFin.irr_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:18:16.866533+00:00
-- url     : https://prove2.me/submissions/0ecf8772-01a4-4115-bef8-8a97349bdfc0

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOrientedFiniteFixesFockPolynomialVecto
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimensionalThetaFunctionsLevelFockDegree
import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCartanInvOneOfOnb
import Definitions.hex_ff.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockCoefficientExtremalEqDiscreteSeries
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RieszEigenvectorSesquilinearFunctionSpaceStatement
import Definitions.hex_9f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionHeisenbergIrreducibleOrthogonalStatement
import Definitions.hex_f0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRealPointFockVacuumPairingScalarStatement
import Definitions.hex_7e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFiniteHeisenbergFockVacuumThetaFunctions
import Theorems.hex_4b.hex_0c.Thm_GlobalTheory_VacSchurFin_irr_theta
import Theorems.hex_a4.hex_1c.Thm_GlobalTheory_VacSchurFin_comp_real
import Theorems.hex_f3.hex_9d.Thm_GlobalTheory_VacSchurFin_vac_heisO_fin
import Theorems.hex_95.hex_72.Thm_GlobalTheory_VacSchurFin_thetaInner_smul_right
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_d0.hex_5c.Thm_GlobalTheory_HeisThetaLaws_heis_theta_laws
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_90.hex_ee.Thm_GlobalTheory_RawLift_thetaInner_smul_right
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_80.hex_de.Thm_GlobalTheory_SplitScalar_finPart_realIdem
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_4f.hex_6a.Thm_GlobalTheory_SplitScalar_infPart_realIdem
import Theorems.hex_3b.hex_17.Thm_GlobalTheory_ThetaSchurBdd_psi_ne_zero
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.VacSchurFin
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
variable {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
namespace GlobalTheory.VacSchurFin
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D), IsStdChar D ψ (-1) →
    IsInfFam θ → ∀ (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ),
    (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) →
    ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 →
    ∀ h e : WO S T → ℂ, IsThetaFunO ψ S T h → IsThetaFunO ψ S T e →
    (∀ τ, IsFockVacAt (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) h) →
    (∀ τ, IsFockVacAt (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) e) →
    (∀ w : WO S T, w.map (infPart D) = 0 → thetaIP μ 𝓕 h (heisO ψ S T w e) = 0) → h = 0 ∨ e = 0 := by
  intro D ψ θ S T hψ hθ sS sT hcS hcT μ 𝓕 hcv h e hh he vh ve hw
  refine irr_theta D ψ S T hψ μ 𝓕 hcv h e hh he fun w => ?_
  set wr : WO S T := w.map fun z => GlobalTheory.SplitScalar.realIdem D * z with hwr
  set wf : WO S T := w - wr with hwf
  have hfin : wf.map (infPart D) = 0 := by
    ext i j
    show infPart D (w i j - GlobalTheory.SplitScalar.realIdem D * w i j) = 0
    rw [RingHom.map_sub, RingHom.map_mul, GlobalTheory.SplitScalar.infPart_realIdem, one_mul, sub_self]
  have hreal : wr.map (finPart D) = 0 := by
    ext i j
    show finPart D (GlobalTheory.SplitScalar.realIdem D * w i j) = 0
    rw [RingHom.map_mul, GlobalTheory.SplitScalar.finPart_realIdem, zero_mul]
  obtain ⟨κ, hκ⟩ := comp_real D ψ θ S T hψ hθ sS sT hcS hcT μ 𝓕 hcv wr hreal
  have laws := GlobalTheory.HeisThetaLaws.heis_theta_laws D ψ hψ S T
  have hs : wr + wf = w := by rw [hwf]; abel
  have e1 : heisO ψ S T wr (heisO ψ S T wf e) = ψ (symplOH S T wr wf) • heisO ψ S T w e := by
    rw [GlobalTheory.SplitScalar.heisO_heisO, hs]
  have e2 := hκ h (heisO ψ S T wf e) hh (laws.1 wf e he) vh (vac_heisO_fin hθ hfin ve)
  rw [e1, thetaInner_smul_right, hw wf hfin, mul_zero] at e2
  exact (mul_eq_zero.1 e2).resolve_left (GlobalTheory.ThetaSchurBdd.psi_ne_zero hψ _)
end GlobalTheory.VacSchurFin
