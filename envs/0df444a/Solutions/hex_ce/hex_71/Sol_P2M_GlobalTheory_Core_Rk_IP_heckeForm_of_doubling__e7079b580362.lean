-- Prove2me | solution 1 for P2M_GlobalTheory_Core_Rk_IP_heckeForm_of_doubling__e7079b580362
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:16:51.639056+00:00
-- url     : https://prove2.me/submissions/d5e77714-4f21-4f54-82ab-d5d968205603

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_cd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeFormOfDoubling
import Definitions.hex_c6.hex_61.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GlobalFormOfSiegelWeil
import Definitions.hex_ee.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeFormOfDoublingStatement
import Definitions.hex_c1.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_HeckeFormOfDoubling
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_d1.hex_be.Thm_GlobalTheory_Core_Rk_IP_localZetaOn_all_of_split_inert
import Theorems.hex_c4.hex_92.Thm_GlobalTheory_Core_Rk_IP_paramBoundOn_all_of_split_inert
import Theorems.hex_63.hex_49.Thm_GlobalTheory_T_doublingSphericalFactorization_of_weilDualPair
import Theorems.hex_a6.hex_f8.Thm_GlobalTheory_T_doubling_eulerProduct_farRight
import Theorems.hex_00.hex_ff.Thm_GlobalTheory_T_globalForm_of_siegel_weil
import Theorems.hex_09.hex_65.Thm_GlobalTheory_T_heckeInnerProductFormula_of_doublingEuler
import Theorems.hex_b5.hex_3a.Thm_GlobalTheory_T_sphericalParameterBound_nonsplit_places
import Theorems.hex_49.hex_c5.Thm_GlobalTheory_T_sphericalParameterBound_split_place
import Theorems.hex_c9.hex_ab.Thm_GlobalTheory_T_unramifiedDoublingIntegral_inert_place
import Theorems.hex_24.hex_99.Thm_GlobalTheory_T_unramifiedDoublingIntegral_splitPlace_adelic
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_T_unramified_doubling_integral_inert_adelic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IP
namespace GlobalTheory.Core.Rk.IP
theorem _root_.solution : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.CuspRapidDecay →
    GlobalTheory.Published.WeilSiegelFormulaUnitary → GlobalTheory.Published.SiegelWeilUnitaryConvergent → _root_.GlobalTheory.Published.DoublingMethodLocalZetaIntegrals →
    GlobalTheory.Published.UnramifiedDoublingGL → ∀ D : D7, HeckeForm D := by
  intro p1 p2 p3 p4 p5 p6 D
  have hU := GlobalTheory.T.unramifiedDoublingIntegral_inert_place
  have hG : GlobalForm D := _root_.GlobalTheory.T.globalForm_of_siegel_weil p1 p2 p3 p4 p5 D
  have hPB := paramBoundOn_all_of_split_inert D (GlobalTheory.T.sphericalParameterBound_split_place D) (GlobalTheory.T.sphericalParameterBound_nonsplit_places hU D)
  have hLZ := localZetaOn_all_of_split_inert D (GlobalTheory.T.unramifiedDoublingIntegral_splitPlace_adelic p6 D) (GlobalTheory.T.unramified_doubling_integral_inert_adelic hU D (GlobalTheory.T.sphericalParameterBound_nonsplit_places hU D))
  have hE : EulerRight D := GlobalTheory.T.doubling_eulerProduct_farRight p2 D (GlobalTheory.T.doublingSphericalFactorization_of_weilDualPair p1 D) hLZ hPB
  exact GlobalTheory.T.heckeInnerProductFormula_of_doublingEuler D hG hE
end GlobalTheory.Core.Rk.IP
