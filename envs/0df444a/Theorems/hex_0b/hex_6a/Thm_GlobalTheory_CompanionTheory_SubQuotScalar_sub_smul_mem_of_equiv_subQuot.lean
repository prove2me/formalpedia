-- Prove2me | Theorems.hex_0b.hex_6a.Thm_GlobalTheory_CompanionTheory_SubQuotScalar_sub_smul_mem_of_equiv_subQuot
-- name    : GlobalTheory.CompanionTheory.SubQuotScalar.sub_smul_mem_of_equiv_subQuot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:34:14.35431+00:00
-- url     : https://prove2.me/theorems/0b6a94d1-869d-5dc6-a95f-8d09d386dd4a
-- title:
--   Sub Quot Scalar: sub smul mem of equiv sub Quot
-- statement:
--   The Sub Quot Scalar construction uses the sub smul mem of equiv sub Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientScalarActionMod.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientScalarActionMod.lean#L9-L27

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_01.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientScalarActionMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubQuotScalar

theorem GlobalTheory.CompanionTheory.SubQuotScalar.sub_smul_mem_of_equiv_subQuot :
    ∀ {M W X : Type} [Group M] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
      (ρ : Representation ℂ M W) (σ : Representation ℂ M X) (S T : Subrepresentation ρ),
      Nonempty ((subQuot S T).Equiv σ) → ∀ (g : M) (c : ℂ), (∀ x, σ g x = c • x) →
        ∀ s ∈ S.toSubmodule, ρ g s - c • s ∈ T.toSubmodule := by sorry
