-- Prove2me | Theorems.hex_3e.hex_e9.Thm_Abuhlail2026_lemma_2_2
-- name    : Abuhlail2026.lemma_2_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T16:53:53.044412+00:00
-- url     : https://prove2.me/theorems/3ee9c550-3458-5e10-91b1-d484e7deeb66
-- title:
--   Lemma 2.2: the $aSb$ test for prime ideals
-- statement:
--   A proper ideal $P$ is prime if and only if $aSb\subseteq P$ implies $a\in P$ or $b\in P$.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Lemma 2.2

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem lemma_2_2 {S : Type*} (R : Demiring S) (P : Set S) (hP : R.IsIdeal P)
    (hne : P ≠ Set.univ) :
    R.IsPrime P ↔ ∀ a b, (∀ s, R.mul (R.mul a s) b ∈ P) → a ∈ P ∨ b ∈ P := by sorry

end Abuhlail2026
