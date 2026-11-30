-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.rows_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:56.474231+00:00
-- url     : https://prove2.me/submissions/6471f65e-a6ad-4b99-93ec-552677e0f225

import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c6.hex_df.Def_Lemmata_GeneralBFactLeftBisAlt_Imports
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Theorems.hex_fe.hex_24.Thm_Formalism_MainNotions_Lnk_sEE_inner
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.LFunctionChainParameters.MatrixLatticeEstimates Matrix NumberField
open Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare (hsSq)
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (D : D7) (V : D.what₂.EE ≃ₗᵢ[ℂ] D.what₂.EE) :
    Orthonormal ℂ (fun k : D.div.RR.ι => D.sEE (V (oE D k))) := by
  rw [orthonormal_iff_ite]
  intro k k'
  rw [sEE_inner, V.inner_map_map, orthonormal_iff_ite.mp (oE D).orthonormal k' k]
  by_cases h : k = k'
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]
end Formalism.MainNotions.Lnk
