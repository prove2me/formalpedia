-- Prove2me | Theorems.hex_41.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_maj_smul_right
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:06:26.574344+00:00
-- url     : https://prove2.me/theorems/41ed4844-cdca-5ea2-b2e3-044c96e7c080
-- title:
--   Div Passage2: maj smul right
-- statement:
--   The Div Passage2 construction uses the maj smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L288-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L288-L290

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
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
  (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_smul_right (v : InfinitePlace K) (a : K) (x y : Fin n → K) :
    majAt (Pi.basisFun K (Fin n)) X v x (a • y) = v.embedding a * majAt (Pi.basisFun K (Fin n)) X v x y := by sorry
