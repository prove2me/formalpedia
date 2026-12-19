-- Prove2me | Theorems.hex_1d.hex_44.Thm_UpperTheory_dualBaseChange_of_frobeniusDuality_of_conjUnder
-- name    : UpperTheory.dualBaseChange_of_frobeniusDuality_of_conjUnder
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:40:38.829884+00:00
-- url     : https://prove2.me/theorems/1d449394-80c1-5123-8795-414b928b0298
-- title:
--   Upper Theory: dual Base Change of frobenius Duality of conj Under
-- statement:
--   The Upper Theory construction uses the dual Base Change of frobenius Duality of conj Under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/DualBaseChangeOfFrobeniusDualityOfConjUnder.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/DualBaseChangeOfFrobeniusDualityOfConjUnder.lean#L7-L46

import Definitions.hex_de.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SignAgreement_ExistsCompositumWithPrimeDegreeGalois
import Definitions.hex_c4.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcPolar
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_44.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_DualBaseChangeOfFrobeniusDualityOfConjUnder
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published UpperTheory.V.Af.Sol

theorem UpperTheory.dualBaseChange_of_frobeniusDuality_of_conjUnder :
    UpperTheory.V.Af.Sol.FrobDualC → UpperTheory.V.Af.Sol.ConjUnder → UpperTheory.V.Af.Sol.DualBcC := by sorry
