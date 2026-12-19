-- Prove2me | solution 1 for GlobalTheory.PerTwClose.twistedPeriodAdmissible_of_rowInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:37:27.114881+00:00
-- url     : https://prove2.me/submissions/39665765-09f7-4c66-a701-a6c8beb273f0

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_28.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerDecTwTOfStd
import Definitions.hex_09.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodDecompositionOfClasswiseTwistedPairStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodTwistsReductionPlaceTuplesStatement
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChoiceExistsStandardChainDataStatement
import Definitions.hex_6f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodTwistOfIntegralRows
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_90.hex_41.Thm_GlobalTheory_PerTwClose_perDecTwT_of_std
import Theorems.hex_00.hex_92.Thm_GlobalTheory_T_admissiblePeriodTwists_reduction_placeTuples
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_T_exists_standardColumnComparisons_trueColumns
import Theorems.hex_ec.hex_83.Thm_GlobalTheory_T_trueColumnChoice_exists_standardChainData
import Theorems.hex_5d.hex_cb.Thm_GlobalTheory_T_twistedPeriodDecomposition_of_classwiseTwistedPairingIntegral
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerTwClose
namespace GlobalTheory.PerTwClose
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l), GlobalTheory.PerQ.RowInt I l Z → ∀ (nch : NChoice (I.rec7 l Z)) (tp : Formalism.L2.Host.TupTied (I.rec7 l Z) (I.cf l Z) nch), tp.xi = I.xi → ∀ Y : DivX (I.rec7 l Z), Formalism.L2.G.Adm2InU.TwistedPeriodAdmissible (I.rec7 l Z) Y (I.tw l l0 Z) := by
  intro B X I hOk hPins l Z l0 hRow nch tp hxi Y
  obtain ⟨C, hC, hLv⟩ := GlobalTheory.T.exists_standardColumnComparisons_trueColumns I hOk hPins l Z
  obtain ⟨t, ht⟩ := GlobalTheory.T.trueColumnChoice_exists_standardChainData I hOk hPins l Z l0 nch tp C hxi hC hLv
  have hT := GlobalTheory.PerTwClose.perDecTwT_of_std I hOk l Z l0 hRow (I.cf l Z) nch tp C t Y ht
  refine GlobalTheory.T.admissiblePeriodTwists_reduction_placeTuples (I.rec7 l Z) Y (I.tw l l0 Z) ?_
  intro u μ hμ _
  exact GlobalTheory.T.twistedPeriodDecomposition_of_classwiseTwistedPairingIntegral (I.rec7 l Z) (I.cf l Z) nch tp C (I.tw l l0 Z) t Y u μ hμ (hT u μ hμ)
end GlobalTheory.PerTwClose
