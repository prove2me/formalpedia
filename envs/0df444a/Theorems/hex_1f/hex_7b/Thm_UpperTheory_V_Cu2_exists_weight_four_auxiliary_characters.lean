-- Prove2me | Theorems.hex_1f.hex_7b.Thm_UpperTheory_V_Cu2_exists_weight_four_auxiliary_characters
-- name    : UpperTheory.V.Cu2.exists_weight_four_auxiliary_characters
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:51:16.296986+00:00
-- url     : https://prove2.me/theorems/1f7bf9a2-8f5d-5d8b-91f3-e7c703cea407
-- title:
--   Cu2: exists weight four auxiliary characters
-- statement:
--   The Cu2 construction uses the exists weight four auxiliary characters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/ExistsWeightFourAuxiliaryCharacters.lean#L141-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/ExistsWeightFourAuxiliaryCharacters.lean#L141-L171

import Definitions.hex_43.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_ExistsSplittingAuxiliaryCharacterForTower
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_b4.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CyclotomicCharPowNTrivial
import Definitions.hex_8e.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSplitPrimeCmDatum
import Definitions.hex_ad.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsThetaCharacterCmDatum
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_DirGPowOne
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_0a.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_ExistsWeightFourAuxiliaryCharacters
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu2

theorem UpperTheory.V.Cu2.exists_weight_four_auxiliary_characters : ExistsSplittingAuxiliaryCharacterForTower := by sorry
