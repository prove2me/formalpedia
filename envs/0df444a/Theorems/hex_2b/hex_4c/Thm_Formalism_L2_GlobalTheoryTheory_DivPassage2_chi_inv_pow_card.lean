-- Prove2me | Theorems.hex_2b.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_chi_inv_pow_card
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.chi_inv_pow_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:58:08.994247+00:00
-- url     : https://prove2.me/theorems/2b4c9b19-9518-5458-a3dd-858dc24d22d5
-- title:
--   Div Passage2: chi inv pow card
-- statement:
--   The Div Passage2 construction uses the chi inv pow card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L24-L26

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ]

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.chi_inv_pow_card (H : Subgroup Γ) (χ : H →* Kˣ) (h : H) :
    (((χ h)⁻¹ : Kˣ) : K) ^ Nat.card H = 1 := by sorry
