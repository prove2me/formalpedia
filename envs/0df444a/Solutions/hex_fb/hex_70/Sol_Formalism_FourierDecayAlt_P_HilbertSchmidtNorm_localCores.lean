-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.HilbertSchmidtNorm.localCores
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:17:53.428105+00:00
-- url     : https://prove2.me/submissions/76c5df7a-be6c-498e-90a3-8554b374cd1e

import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
import Theorems.hex_5c.hex_70.Thm_Formalism_FourierDecayAlt_Final_gram_determinant_dual_bound_a
import Theorems.hex_29.hex_f3.Thm_Formalism_FourierDecayAlt_Final_jx_axiomsFromFamilies
import Theorems.hex_70.hex_26.Thm_Formalism_FourierDecayAlt_Final_jx_axiomsFromSystems
import Theorems.hex_73.hex_fe.Thm_Formalism_FourierDecayAlt_Final_jx_blockDiagPSD
import Theorems.hex_90.hex_70.Thm_Formalism_FourierDecayAlt_Final_jx_diagPhase
import Theorems.hex_4d.hex_f9.Thm_Formalism_FourierDecayAlt_Final_jx_diagScale
import Theorems.hex_64.hex_b6.Thm_Formalism_FourierDecayAlt_Final_jx_globalOfLocal
import Theorems.hex_29.hex_dd.Thm_Formalism_FourierDecayAlt_Final_jx_kernelOfLocal
import Theorems.hex_35.hex_7c.Thm_Formalism_FourierDecayAlt_Final_jx_localKernelPSD
import Theorems.hex_9d.hex_e2.Thm_Formalism_FourierDecayAlt_Final_jx_localPullback
import Theorems.hex_9e.hex_ce.Thm_Formalism_FourierDecayAlt_Final_jx_localUnitHeads
import Theorems.hex_ce.hex_41.Thm_Formalism_FourierDecayAlt_Final_jx_outsideDomination
import Theorems.hex_c4.hex_bf.Thm_Formalism_FourierDecayAlt_Final_jx_outsideSysOk
import Theorems.hex_65.hex_74.Thm_Formalism_FourierDecayAlt_Final_jx_pSDAgree
import Theorems.hex_da.hex_4c.Thm_Formalism_FourierDecayAlt_Final_jx_phaseOk
import Theorems.hex_eb.hex_71.Thm_Formalism_FourierDecayAlt_Final_jx_productDomination
import Theorems.hex_90.hex_89.Thm_Formalism_FourierDecayAlt_Final_jx_productLemma
import Theorems.hex_bd.hex_10.Thm_Formalism_FourierDecayAlt_Final_jx_scaleOk
import Theorems.hex_ef.hex_d2.Thm_Formalism_FourierDecayAlt_Final_jx_schurProduct
import Theorems.hex_87.hex_1a.Thm_Formalism_FourierDecayAlt_Final_jx_topPullback
import Theorems.hex_9c.hex_7f.Thm_Formalism_FourierDecayAlt_Final_jx_topUnitHeads
import Theorems.hex_07.hex_c5.Thm_Formalism_FourierDecayAlt_Final_jx_uniformMajorantOn
import Theorems.hex_f9.hex_fb.Thm_Formalism_FourierDecayAlt_Final_latticeAverage_of_gram
import Theorems.hex_50.hex_9e.Thm_Formalism_FourierDecayAlt_Final_ns_block_diagonal
import Theorems.hex_fc.hex_92.Thm_Formalism_FourierDecayAlt_Final_ns_support
import Theorems.hex_47.hex_ff.Thm_Formalism_FourierDecayAlt_Final_parahoric_gram_matrix
import Theorems.hex_30.hex_11.Thm_Formalism_FourierDecayAlt_Final_singleBlockParseval_true
import Theorems.hex_9b.hex_2a.Thm_Formalism_FourierDecayAlt_Final_singleBlockThetaProps_true
import Theorems.hex_0f.hex_88.Thm_Formalism_FourierDecayAlt_Final_tc_domAfterOfLocal
import Theorems.hex_b6.hex_80.Thm_Formalism_FourierDecayAlt_Final_tc_domMinOfText
import Theorems.hex_d5.hex_51.Thm_Formalism_FourierDecayAlt_Final_theta_equality_first
import Theorems.hex_30.hex_80.Thm_Formalism_FourierDecayAlt_Final_zero_level_ones_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HilbertSchmidtNorm
open Formalism.FourierDecayAlt.PB Finset NumberField
open scoped ComplexOrder ComplexConjugate
open Classical
namespace Formalism.FourierDecayAlt.P.HilbertSchmidtNorm
theorem _root_.solution : Formalism.FourierDecayAlt.PB.LocalCores :=
  ⟨Formalism.FourierDecayAlt.Final.jx_pSDAgree,
   Formalism.FourierDecayAlt.Final.jx_schurProduct,
   Formalism.FourierDecayAlt.Final.jx_productDomination,
   Formalism.FourierDecayAlt.Final.jx_diagScale,
   Formalism.FourierDecayAlt.Final.jx_diagPhase,
   Formalism.FourierDecayAlt.Final.jx_blockDiagPSD,
   Formalism.FourierDecayAlt.Final.jx_productLemma,
   Formalism.FourierDecayAlt.Final.jx_scaleOk,
   Formalism.FourierDecayAlt.Final.jx_phaseOk,
   Formalism.FourierDecayAlt.Final.jx_outsideSysOk,
   Formalism.FourierDecayAlt.Final.jx_outsideDomination,
   Formalism.FourierDecayAlt.Final.jx_localPullback,
   Formalism.FourierDecayAlt.Final.jx_localUnitHeads,
   Formalism.FourierDecayAlt.Final.jx_topPullback,
   Formalism.FourierDecayAlt.Final.jx_topUnitHeads,
   Formalism.FourierDecayAlt.Final.jx_globalOfLocal,
   Formalism.FourierDecayAlt.Final.jx_uniformMajorantOn,
   Formalism.FourierDecayAlt.Final.jx_axiomsFromSystems,
   Formalism.FourierDecayAlt.Final.jx_axiomsFromFamilies,
   Formalism.FourierDecayAlt.Final.jx_kernelOfLocal,
   Formalism.FourierDecayAlt.Final.jx_localKernelPSD,
   Formalism.FourierDecayAlt.Final.tc_domMinOfText,
   Formalism.FourierDecayAlt.Final.tc_domAfterOfLocal,
   Formalism.FourierDecayAlt.Final.gram_determinant_dual_bound_a,
   Formalism.FourierDecayAlt.Final.parahoric_gram_matrix,
   Formalism.FourierDecayAlt.Final.zero_level_ones_vector,
   Formalism.FourierDecayAlt.Final.singleBlockParseval_true,
   Formalism.FourierDecayAlt.Final.theta_equality_first,
   Formalism.FourierDecayAlt.Final.singleBlockThetaProps_true,
   Formalism.FourierDecayAlt.Final.ns_support,
   Formalism.FourierDecayAlt.Final.ns_block_diagonal,
   Formalism.FourierDecayAlt.Final.latticeAverage_of_gram⟩
end Formalism.FourierDecayAlt.P.HilbertSchmidtNorm
