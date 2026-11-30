-- Prove2me | Theorems.hex_29.hex_52.Thm_GlobalTheory_CompanionTheory_JmSub_exists_subQuot_of_jm_ne_zero
-- name    : GlobalTheory.CompanionTheory.JmSub.exists_subQuot_of_jm_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:34:10.027975+00:00
-- url     : https://prove2.me/theorems/2952132f-5c4d-5c9f-a593-16e000f9144a
-- title:
--   Jm Sub: exists sub Quot of jm ne zero
-- statement:
--   The Jm Sub construction uses the exists sub Quot of jm ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityNeZeroSubquotient.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityNeZeroSubquotient.lean#L11-L29

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_53.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityNeZeroSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JmSub

theorem GlobalTheory.CompanionTheory.JmSub.exists_subQuot_of_jm_ne_zero :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    ∀ {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GL (Fin N) k) V), Zc.jm x hd π ≠ 0 →
      ∃ S T : Subrepresentation (jac (stdBlocks (fun a => (x a).1) hd) π),
        Nonempty ((subQuot S T).Equiv (piTensor fun a => (x a).rep)) := by sorry
