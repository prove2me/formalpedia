-- Prove2me | Theorems.hex_02.hex_83.Thm_GlobalTheory_DepthUnf_depthK_of_hypotheses_alt
-- name    : GlobalTheory.DepthUnf.depthK_of_hypotheses_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:42:21.820612+00:00
-- url     : https://prove2.me/theorems/0283ef10-fb0e-5edd-a33c-cb95463b65cb
-- title:
--   Depth Unf: depth K of hypotheses alt
-- statement:
--   The Depth Unf construction uses the depth K of hypotheses alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/DepthOfSumBound.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/DepthOfSumBound.lean#L12-L38

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_87.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOfSumBound
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_b3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOfSumBoundStatement
import Definitions.hex_33.hex_c2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DepthOfSumBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.DepthUnf GlobalTheory.SumSize GlobalTheory.RowClaim
open GlobalTheory GlobalTheory.DepthUnf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.DepthUnf.depthK_of_hypotheses_alt : _root_.GlobalTheory.FunPr.ThetaLocalInputs → SumOKK → DepthK := by sorry
