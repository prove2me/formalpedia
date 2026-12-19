-- Prove2me | Theorems.hex_05.hex_a8.Thm_GlobalTheory_KerConjMean_kernel_conj_mean_pairing_standard_KType
-- name    : GlobalTheory.KerConjMean.kernel_conj_mean_pairing_standard_KType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:00:02.224125+00:00
-- url     : https://prove2.me/theorems/05a8f899-276a-5d47-b25f-b16eed753acd
-- title:
--   Ker Conj Mean: kernel conj mean pairing standard KType
-- statement:
--   The Ker Conj Mean construction uses the kernel conj mean pairing standard KType property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/KernelConjMeanPairingStandardKType.lean#L19-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/KernelConjMeanPairingStandardKType.lean#L19-L47

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_c9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryDepthPairStandard
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_6e.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ConjTopAtOfRankLeOfWeightLe
import Definitions.hex_1f.hex_65.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ConjugateRowBoundOfDictionary
import Definitions.hex_96.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryDepthPairStandardStatement
import Definitions.hex_94.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_KernelConjMeanPairingStandardKType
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
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean GlobalTheory.SumSize.OppConj
open GlobalTheory GlobalTheory.KerConjMean
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.KerConjMean.kernel_conj_mean_pairing_standard_KType : _root_.GlobalTheory.FunPr.ThetaLocalInputs → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → PairStdK := by sorry
