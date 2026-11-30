-- Prove2me | Theorems.hex_2f.hex_7c.Thm_LateralTheory_EtaleFoundations_BasicPf_freeGen_map
-- name    : LateralTheory.EtaleFoundations.BasicPf.freeGen_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:37.409136+00:00
-- url     : https://prove2.me/theorems/2f7c3a4b-dda8-5e73-8bf1-d8f2396c6297
-- title:
--   Basic Pf: free Gen map
-- statement:
--   The Basic Pf construction uses the free Gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainEvaluationPrecompSpaceMap.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialCochainEvaluationPrecompSpaceMap.lean#L63-L68

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_d0.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainEvaluationPrecompSpaceMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.BasicPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.BasicPf.freeGen_map {P Q : PSh} (η : P ⟶ Q) (U : Scheme.{0}) (x : P.obj (op U)) :
    (((free R).map η).hom.app (op U)).hom (freeGen R P U x) = freeGen R Q U (η.app (op U) x) := by sorry
