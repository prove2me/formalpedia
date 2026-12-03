-- Prove2me | Theorems.hex_11.hex_de.Thm_GlobalTheory_EtC_isField_aic_sh
-- name    : GlobalTheory.EtC.isField_aic_sh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:48.279345+00:00
-- url     : https://prove2.me/theorems/11de3c16-dee7-5c8a-87dd-a55d663ded23
-- title:
--   Et C: is Field aic sh
-- statement:
--   The Et C construction uses the is Field aic sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictlyHenselianOfIsFieldMonicRoots.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictlyHenselianOfIsFieldMonicRoots.lean#L7-L20

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_2f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictlyHenselianOfIsFieldMonicRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.isField_aic_sh : ∀ (T : Type) [CommRing T], IsField T → AIC T → SH T := by sorry
