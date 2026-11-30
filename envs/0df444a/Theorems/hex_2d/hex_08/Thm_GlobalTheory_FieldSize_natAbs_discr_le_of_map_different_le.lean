-- Prove2me | Theorems.hex_2d.hex_08.Thm_GlobalTheory_FieldSize_natAbs_discr_le_of_map_different_le
-- name    : GlobalTheory.FieldSize.natAbs_discr_le_of_map_different_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:13:29.475482+00:00
-- url     : https://prove2.me/theorems/2d0840bb-41a6-5b94-8204-0964adc51f14
-- title:
--   Field Size: nat Abs discr le of map different le
-- statement:
--   The Field Size construction uses the nat Abs discr le of map different le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeSupAdd.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/FieldSizeSupAdd.lean#L11-L22

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_90.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MapDifferentLeDifferentSupIntermediateFieldStatement
import Definitions.hex_9c.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeSupAdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldSize

theorem GlobalTheory.FieldSize.natAbs_discr_le_of_map_different_le (F F' L : Type) [Field F] [Field F'] [Field L]
    [NumberField F] [NumberField F'] [NumberField L] [Algebra F L] [Algebra F' L]
    (h : (differentIdeal ℤ (𝓞 F')).map (algebraMap (𝓞 F') (𝓞 L)) ≤ differentIdeal (𝓞 F) (𝓞 L)) :
    (discr L).natAbs ≤ (discr F').natAbs ^ Module.finrank F' L * (discr F).natAbs ^ Module.finrank F L := by sorry
