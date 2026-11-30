-- Prove2me | Theorems.hex_31.hex_51.Thm_GlobalTheory_T_subquotient_scalar_action_mod
-- name    : GlobalTheory.T.subquotient_scalar_action_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:45:15.264365+00:00
-- url     : https://prove2.me/theorems/3151f7b0-d7ae-5c9e-8492-765c44db3b0e
-- title:
--   T: subquotient scalar action mod
-- statement:
--   The T construction uses the subquotient scalar action mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientScalarActionModStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientScalarActionModStatement.lean#L7-L8

import Mathlib
import Definitions.hex_01.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientScalarActionMod
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_e4.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientScalarActionModStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subquotient_scalar_action_mod : ∀ {M W X : Type} [Group M] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ M W) (σ : Representation ℂ M X) (S T : Subrepresentation ρ), Nonempty ((subQuot S T).Equiv σ) → ∀ (g : M) (c : ℂ), (∀ x, σ g x = c • x) → ∀ s ∈ S.toSubmodule, ρ g s - c • s ∈ T.toSubmodule := by sorry
