-- Prove2me | Theorems.hex_15.hex_3f.Thm_LateralTheory_EtaleFoundations_EvB_freeGen_map
-- name    : LateralTheory.EtaleFoundations.EvB.freeGen_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:54.103139+00:00
-- url     : https://prove2.me/theorems/153f4396-474d-4c8b-a28e-095c07368ec7
-- title:
--   Ev B: free Gen map
-- statement:
--   The Ev B construction uses the free Gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalBasicPropertiesHold.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainCochainEvalBasicPropertiesHold.lean#L54-L63

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_c3.hex_4d.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalBasicPropertiesHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvB
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.EvB.freeGen_map {P Q : PSh} (f : P ⟶ Q) U x :
    Sec.map ((free R).map f) (freeGen R P U x) = freeGen R Q U (f.app (op U) x) := by sorry
