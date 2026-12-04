-- Prove2me | Theorems.hex_47.hex_21.Thm_GlobalTheory_GoodFamilyOfChars_asAlg_mem
-- name    : GlobalTheory.GoodFamilyOfChars.asAlg_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:03:39.223756+00:00
-- url     : https://prove2.me/theorems/47218af8-32d5-575e-97fd-d9d6db2e9bd7
-- title:
--   Good Family Of Chars: as Alg mem
-- statement:
--   The Good Family Of Chars construction uses the as Alg mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodFamilyGivenCharactersMultiplicityOne.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodFamilyGivenCharactersMultiplicityOne.lean#L31-L36

import Mathlib
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_fa.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSet
import Definitions.hex_74.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodFamilyGivenCharactersMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.DIV NumberField
open GlobalTheory GlobalTheory.GoodFamilyOfChars
variable {K : Type} [Field K] {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module K W]

theorem GlobalTheory.GoodFamilyOfChars.asAlg_mem (τ : Representation K G W) (U : Submodule K W) (hU : ∀ g : G, ∀ w ∈ U, τ g w ∈ U)
    (a : MonoidAlgebra K G) : ∀ w ∈ U, τ.asAlgebraHom a w ∈ U := by sorry
