-- Prove2me | Theorems.hex_20.hex_1d.Thm_UpperTheory_exists_twoChart_adjoinRoot_laurent
-- name    : UpperTheory.exists_twoChart_adjoinRoot_laurent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:31.594818+00:00
-- url     : https://prove2.me/theorems/201d3584-3ef2-4146-bdab-0d44c68c69b5
-- title:
--   Upper Theory: exists two Chart adjoin Root laurent
-- statement:
--   The Upper Theory construction uses the exists two Chart adjoin Root laurent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsTwoChartAdjoinRootLaurent.lean#L318-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsTwoChartAdjoinRootLaurent.lean#L318-L339

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_6c.hex_10.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsTwoChartAdjoinRootLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.Et

theorem UpperTheory.exists_twoChart_adjoinRoot_laurent :
    ∀ (A : Type) [CommRing A] (P : Polynomial (LaurentPolynomial A)), P.Monic → ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ T : TC A (AdjoinRoot P), T.Fin ∧ T.Coord ∧
      T.t = AdjoinRoot.of P (LaurentPolynomial.T 1) ∧ T.s = AdjoinRoot.of P (LaurentPolynomial.T (-1)) ∧
      T.B = Algebra.adjoin A {T.t, T.t ^ k * AdjoinRoot.root P} ∧ T.C = Algebra.adjoin A {T.s, T.s ^ k * AdjoinRoot.root P} := by sorry
