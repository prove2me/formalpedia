-- Prove2me | Theorems.hex_00.hex_5c.Thm_GlobalTheory_HodgeConjLength_torsLen_diag
-- name    : GlobalTheory.HodgeConjLength.torsLen_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:32.26455+00:00
-- url     : https://prove2.me/theorems/005cb97f-4975-4302-9409-53279e204112
-- title:
--   Hodge Conj Length: tors Len diag
-- statement:
--   The Hodge Conj Length construction uses the tors Len diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L79-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L79-L133

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]

theorem GlobalTheory.HodgeConjLength.torsLen_diag [IsDomain R] {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι R A)
    (f : κ ↪ ι) (a : κ → R) (ha : ∀ k, a k ≠ 0) (P : Submodule R A)
    (hP : P = span R (Set.range fun k => a k • b (f k))) :
    Module.length R (torsion R (A ⧸ P)) = ∑ k, Ring.ord R (a k) := by sorry
