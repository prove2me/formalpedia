-- Prove2me | Theorems.hex_1a.hex_3e.Thm_GlobalTheory_CompanionTheory_FieldGen_isAlgebraic_adjoin_range_self
-- name    : GlobalTheory.CompanionTheory.FieldGen.isAlgebraic_adjoin_range_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:15.510891+00:00
-- url     : https://prove2.me/theorems/1a3eb535-bc89-50f4-9829-9cdf8bc1c71f
-- title:
--   Field Gen: is Algebraic adjoin range self
-- statement:
--   The Field Gen construction uses the is Algebraic adjoin range self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgIndepOfSameAdjoin.lean#L5-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgIndepOfSameAdjoin.lean#L5-L47

import Mathlib
import Definitions.hex_1d.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgIndepOfSameAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FieldGen

theorem GlobalTheory.CompanionTheory.FieldGen.isAlgebraic_adjoin_range_self {k E σ : Type} [Field k] [Field E] [Algebra k E] (y : σ → E) :
    Algebra.IsAlgebraic
      (Algebra.adjoin k (Set.range fun j =>
        (⟨y j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩ :
          IntermediateField.adjoin k (Set.range y))))
      (IntermediateField.adjoin k (Set.range y)) := by sorry
