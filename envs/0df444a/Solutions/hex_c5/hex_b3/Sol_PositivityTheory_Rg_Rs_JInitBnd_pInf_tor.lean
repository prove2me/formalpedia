-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JInitBnd.pInf_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T06:39:18.988215+00:00
-- url     : https://prove2.me/submissions/9170cca7-87a8-485d-a693-62e6b133c890

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Theorems.hex_0b.hex_72.Thm_PositivityTheory_Rg_Rs_JInitBnd_pInf_infId
import Theorems.hex_e5.hex_19.Thm_GlobalTheory_CuspBoundSiegel_posIdele_exp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits



set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JInitBnd
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.JInitBnd
theorem _root_.solution (x : Fin n → ℝ) : Matrix.GeneralLinearGroup.map (pInf E) (An.tor E x) = dg x := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Matrix.GeneralLinearGroup.map_apply, An.tor, dg, coe_diagUnits, coe_diagUnits, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs
  · rw [GlobalTheory.CuspBoundSiegel.posIdele_exp, pInf_infId]
  · exact map_zero _
end PositivityTheory.Rg.Rs.JInitBnd
