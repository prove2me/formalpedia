-- Prove2me | Theorems.hex_0b.hex_78.Thm_GlobalTheory_T_noether_normalization_homogeneous
-- name    : GlobalTheory.T.noether_normalization_homogeneous
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T01:13:53.89219+00:00
-- url     : https://prove2.me/theorems/0b7859a7-c51b-5512-9924-fca52c2134aa
-- title:
--   T: noether normalization homogeneous
-- statement:
--   The T construction uses the noether normalization homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneousStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneousStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
import Mathlib
import Definitions.hex_05.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.noether_normalization_homogeneous : ∀ (K : Type) [Field K] [Infinite K] (N : ℕ) (I : Ideal (MvPolynomial (Fin (N + 1)) K)), I ≠ ⊤ → (∀ f ∈ I, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ I) → ∃ (e m : ℕ) (y : Fin m → MvPolynomial (Fin (N + 1)) K), 0 < e ∧ (∀ i, (y i).IsHomogeneous e) ∧ AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (y i)) ∧ Module.Finite (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (y i))) (MvPolynomial (Fin (N + 1)) K ⧸ I) := by sorry
