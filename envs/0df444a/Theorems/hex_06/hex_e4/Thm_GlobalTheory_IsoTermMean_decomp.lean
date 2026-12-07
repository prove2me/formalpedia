-- Prove2me | Theorems.hex_06.hex_e4.Thm_GlobalTheory_IsoTermMean_decomp
-- name    : GlobalTheory.IsoTermMean.decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:17:31.446332+00:00
-- url     : https://prove2.me/theorems/06e48f93-b7bb-5ee5-8764-b2b6698a4830
-- title:
--   Iso Term Mean: decomp
-- statement:
--   The Iso Term Mean construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotropicTermMeanInvariantUnipotentRadical.lean#L177-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotropicTermMeanInvariantUnipotentRadical.lean#L177-L205

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilCompatibleOfSameSplittingCharacterStatement
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_89.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalTargetPreservesIsotropicMeanStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharactersStatement
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_f5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMeanStatement
import Definitions.hex_0a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicTermMeanInvariantUnipotentRadical
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_4d.hex_5f.Thm_GlobalTheory_EtaProduct_decomp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_UnitarySwap_SelfDual_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IsoTermMean
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
variable {D : D7}
local infixl:70 " ⬝ₘ " => HMul.hMul

theorem GlobalTheory.IsoTermMean.decomp (V V' W : HSp D) {r s : ℕ} (C C' : Matrix (Fin V.rank) (Fin r) D.host.E)
    (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E)
    (hI : (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) =
      (C.map (incA D) : Matrix (Fin V.rank) (Fin r) (AE D)) ⬝ₘ
        ((adj D C' * V.gram).map (incA D) : Matrix (Fin r) (Fin V.rank) (AE D)) +
      (B.map (incA D) : Matrix (Fin V.rank) (Fin V'.rank) (AE D)) ⬝ₘ
        ((V'.gram⁻¹ * adj D B * V.gram).map (incA D) : Matrix (Fin V'.rank) (Fin V.rank) (AE D)) +
      (C'.map (incA D) : Matrix (Fin V.rank) (Fin r) (AE D)) ⬝ₘ
        ((adj D C * V.gram).map (incA D) : Matrix (Fin r) (Fin V.rank) (AE D)))
    (Lm : Matrix (Fin W.rank) (Fin s) (AE D)) (K : Matrix (Fin s) (Fin V.rank) (AE D))
    (M : Matrix (Fin V.rank) (Fin V.rank) (AE D))
    (hM : (M - 1) ⬝ₘ (C.map (incA D) : Matrix (Fin V.rank) (Fin r) (AE D)) = 0) :
    (Lm ⬝ₘ K ⬝ₘ M : WO V W) =
      isoPart V W C (Lm ⬝ₘ (K ⬝ₘ (M - 1) ⬝ₘ (C'.map (incA D) : Matrix (Fin V.rank) (Fin r) (AE D)))) +
        (midPart V V' W B (Lm ⬝ₘ (K ⬝ₘ (M - 1) ⬝ₘ (B.map (incA D) : Matrix (Fin V.rank) (Fin V'.rank) (AE D)))) +
          Lm ⬝ₘ K) := by sorry
