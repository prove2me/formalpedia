-- Prove2me | Theorems.hex_0e.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_comm_typeProj
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.comm_typeProj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:58:07.987655+00:00
-- url     : https://prove2.me/theorems/0ecb46ec-5152-58a0-96db-83a4995b7077
-- title:
--   Div Passage2: comm type Proj
-- statement:
--   The Div Passage2 construction uses the comm type Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L92-L96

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
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.comm_typeProj (ρ : Γ →* Matrix (Fin n) (Fin n) K) (H : Subgroup Γ) (χ : H →* Kˣ)
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ g, M * ρ g = ρ g * M) :
    M * typeProj ρ H χ = typeProj ρ H χ * M := by sorry
