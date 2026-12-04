-- Prove2me | Theorems.hex_18.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_es_fix
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.es_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:58:32.118895+00:00
-- url     : https://prove2.me/theorems/182f774c-96b2-5e66-aa5f-243f427f8f91
-- title:
--   Div Passage2: es fix
-- statement:
--   The Div Passage2 construction uses the es fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L368-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L368-L373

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.es_fix (hO1 : ∀ s, A.es s * A.es s = A.es s) (P : Matrix (Fin A.Dg) (Fin A.Dg) K) (s : A.S)
    (hc : A.es s * P = P * A.es s) {x : Fin A.Dg → K} (hx : x ∈ LinearMap.range (P * A.es s).mulVecLin) :
    A.es s *ᵥ x = x := by sorry
