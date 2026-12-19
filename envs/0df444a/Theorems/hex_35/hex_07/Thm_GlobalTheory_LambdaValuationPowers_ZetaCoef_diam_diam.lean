-- Prove2me | Theorems.hex_35.hex_07.Thm_GlobalTheory_LambdaValuationPowers_ZetaCoef_diam_diam
-- name    : GlobalTheory.LambdaValuationPowers.ZetaCoef.diam_diam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T19:11:07.823295+00:00
-- url     : https://prove2.me/theorems/350788ef-254f-5606-8de6-0e7ab0111f23
-- title:
--   Zeta Coef: diam diam
-- statement:
--   The Zeta Coef construction uses the diam diam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmValuationNewformCongruence.lean#L151-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmValuationNewformCongruence.lean#L151-L159

import Mathlib
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_1e.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaSystemFixedExponent
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_ff.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenfunctionalZeroProjection
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_48.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HtCoLOfEq
import Definitions.hex_35.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleHodgeTateZetaClassParams
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ActWBOfInvariant
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPrimitiveRootEOmLevel
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFunctionalOddWeightOddPrimeStatement
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueModPrimePowDiamondIndepende
import Definitions.hex_20.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBActSgDDiamIff
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondAction
import Definitions.hex_74.hex_25.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_Thdiam
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFR2
import Definitions.hex_75.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuationNewformCongruence
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2c.hex_94.Thm_GlobalTheory_KummerEisensteinGalois_IsLamFR2_diam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.KZ GlobalTheory.Ord2 GlobalTheory.K4
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.ZetaCoef
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LambdaValuationPowers.ZetaCoef.diam_diam {ε : Ω →+* ℂ} (X : Tower Ω ε) {N w a b k : ℕ} (ha : Nat.Coprime a N) (hb : Nat.Coprime b N)
    (hk : k ≡ a * b [MOD N]) {f : X.Fn l} (hf : f ∈ X.B N l w) : X.diam N l b (X.diam N l a f) = X.diam N l k f := by sorry
