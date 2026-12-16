-- Prove2me | Theorems.hex_3b.hex_9d.Thm_GlobalTheory_RefSum_WFree_conj_eq_neg
-- name    : GlobalTheory.RefSum.WFree.conj_eq_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:31:47.689499+00:00
-- url     : https://prove2.me/theorems/3b9d58c5-96c6-5407-b45c-16e3cb72d298
-- title:
--   WFree: conj eq neg
-- statement:
--   The WFree construction uses the conj eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReferenceExponentPrimeBound.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReferenceExponentPrimeBound.lean#L22-L23

import Mathlib
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_8b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasUnramifiedIntegralFramedPointsOfGoodPlacesStatement
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCoverStatement
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwSecOfConst
import Definitions.hex_77.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvPow
import Definitions.hex_19.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdConjDifferentAndSum
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeySectionInverseRootTwistingSectionSpreadStatement
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLocusExponentTwistingSectionMulLeStatement
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraSide
import Definitions.hex_97.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceExponentPrimeBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_04.hex_e0.Thm_Formalism_LFunctionChainParameters_characterSumData_PB_conj_eq_neg
import Theorems.hex_c6.hex_29.Thm_GlobalTheory_KS_DimPEL_conj_eq_neg
import Theorems.hex_7e.hex_4f.Thm_GlobalTheory_RationalIntegralCoordinates_conj_eq_neg
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.WFree

theorem GlobalTheory.RefSum.WFree.conj_eq_neg {z : ℂ} {d : ℕ} (hd : 0 < d) (h : z ^ 2 = -(d : ℂ)) : (starRingEnd ℂ) z = -z ∧ z ≠ 0 := by sorry
