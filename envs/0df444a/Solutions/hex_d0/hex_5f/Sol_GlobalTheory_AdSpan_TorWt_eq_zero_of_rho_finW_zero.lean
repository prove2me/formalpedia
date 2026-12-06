-- Prove2me | solution 1 for GlobalTheory.AdSpan.TorWt.eq_zero_of_rho_finW_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:55:15.897846+00:00
-- url     : https://prove2.me/submissions/3600193a-fae5-4354-b43d-5678f26fdc31

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestFunctionOfFockVacuumThetaFunctionStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_97.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeriesStatement
import Definitions.hex_a7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLawsStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectorsStatement
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensityStatement
import Definitions.hex_d1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeightStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_23.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusActsFockVectorRowHighest
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_T_realPeriodMap_homeomorph_riemannForm_density
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_T_realPoints_classicalModel_realVectorSpace
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_T_symplecticCharacter_real_finite_points_match
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_T_thetaFunction_space_heisenberg_laws
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_thetaKernel_orthonormalFrame_inDomain_periodLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem solution (C : Ctx S T) {F : WO S T → ℂ} (hF : C.IsTh F)
    (h0 : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, C.rho (finW S T y) F 0 = 0) : F = 0 := by
  obtain ⟨h0th, hlin, hfl⟩ := GlobalTheory.T.thetaFunction_space_heisenberg_laws D S T C
  have key := (hfl F hF).2.2.2.1
  have r0 : IsRealPt (0 : WO S T) := by
    ext i j
    simp
  have hv : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, F (-(ratW T S yᵀ - finW S T y)) = 0 := by
    intro y
    have e := key y 0 r0
    rw [h0 y, zero_sub] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨R, hRc, -, hadd, -, hR2, -, hfin, -⟩ := GlobalTheory.T.realPoints_classicalModel_realVectorSpace D S T C
  have hrat := (GlobalTheory.T.symplecticCharacter_real_finite_points_match D S T C).2.2.2.2.2.2.2
  obtain ⟨B, hB⟩ := (GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).1
  have hdom := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.1
  have hd := (GlobalTheory.T.realPeriodMap_homeomorph_riemannForm_density D.host.E T.rank C.X C.g C.q0 C.hr C.bas C.idx S.rank C.sympl C.even _ hdom).2.2.2.1
  have hRe : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, R (embR C.X y) = ratW T S yᵀ - finW S T y := by
    intro y
    obtain ⟨h1, h2, h3, -⟩ := hrat y
    have e : C.realPt (ratW T S yᵀ - finW S T y) = embR C.X y := by
      have := hadd (ratW T S yᵀ - finW S T y) (finW S T y)
      rw [sub_add_cancel, h1, hfin _ h2, add_zero] at this
      exact this.symm
    rw [← e, hR2 _ h3]
  have hG : (fun v => F (-(R v))) = fun _ => (0 : ℂ) := by
    refine hd.equalizer (hF.cont.comp (continuous_neg.comp hRc)) continuous_const (funext fun y => ?_)
    simp only [Function.comp_apply]
    rw [hRe y]
    exact hv y
  refine (hlin F 0 hF h0th).2 fun w hw => ?_
  have e := congrFun hG (-(C.realPt w))
  rw [map_neg, neg_neg, hR2 w hw] at e
  rw [e]
  rfl
