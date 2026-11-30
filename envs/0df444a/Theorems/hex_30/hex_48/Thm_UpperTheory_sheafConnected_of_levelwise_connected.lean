-- Prove2me | Theorems.hex_30.hex_48.Thm_UpperTheory_sheafConnected_of_levelwise_connected
-- name    : UpperTheory.sheafConnected_of_levelwise_connected
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:38:34.878757+00:00
-- url     : https://prove2.me/theorems/3048af26-bcdb-5d4f-9e3d-867253037b47
-- title:
--   Upper Theory: sheaf Connected of levelwise connected
-- statement:
--   The Upper Theory construction uses the sheaf Connected of levelwise connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SheafConnectedOfLevelwiseConnected.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SheafConnectedOfLevelwiseConnected.lean#L108-L112

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RedShDefs
import Definitions.hex_51.hex_ca.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CochainPullbackBijectiveOfTermwiseBijectiveInjec
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsBasicStatement
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
import Definitions.hex_ee.hex_d1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SheafConnectedOfLevelwiseConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem UpperTheory.sheafConnected_of_levelwise_connected :
    ∀ (R : Type) [CommRing R] (F : Shv R) {E' E : Spc} (p : E' ⟶ E) (m : ℤ), (∀ k : ℕ, UpperTheory.RedSh.Conn (disc.map (p.app (op (SimplexCategory.mk k)))) F (m - k)) → UpperTheory.RedSh.Conn p F m := by sorry
