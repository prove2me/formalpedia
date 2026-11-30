-- Prove2me | Theorems.hex_2b.hex_7c.Thm_GroundTheory_Automorphic_IsStrictUpper_isNilpotent
-- name    : GroundTheory.Automorphic.IsStrictUpper.isNilpotent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:18.211239+00:00
-- url     : https://prove2.me/theorems/2b7cd037-828b-55fb-b1a6-faf81c87cddd
-- title:
--   Is Strict Upper: is Nilpotent
-- statement:
--   The Is Strict Upper construction uses the is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L110-L111

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]

theorem GroundTheory.Automorphic.IsStrictUpper.isNilpotent {X : Matrix n n 𝕜} (hX : IsStrictUpper X) : IsNilpotent X := by sorry
