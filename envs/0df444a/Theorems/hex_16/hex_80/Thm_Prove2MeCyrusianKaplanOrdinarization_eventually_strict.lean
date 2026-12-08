-- Prove2me | Theorems.hex_16.hex_80.Thm_Prove2MeCyrusianKaplanOrdinarization_eventually_strict
-- name    : Prove2MeCyrusianKaplanOrdinarization.eventually_strict
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:22:54.384477+00:00
-- url     : https://prove2.me/theorems/1680417d-5300-550d-ad43-922b9c59f13c
-- title:
--   Strict increase from a genus depending on r
-- statement:
--   For every positive fixed ordinarization number r, there is a genus threshold after which the genus-g count is strictly smaller than the genus-(g+1) count. [Original source](https://arxiv.org/html/2506.10222) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cyrusian-kaplan-ordinarization/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cyrusian-kaplan-ordinarization/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cyrusian-kaplan-ordinarization/FORMALIZATION.md)
-- source:
--   Cyrusian and Kaplan, Ordinarization numbers of numerical semigroups, Proposition 1.4, Theorem 3.4 and Remark 3.7, https://arxiv.org/html/2506.10222

import Definitions.hex_32.hex_8c.Def_Prove2MeCyrusianKaplanOrdinarization

open Prove2MeCyrusianKaplanOrdinarization

open scoped BigOperators

theorem Prove2MeCyrusianKaplanOrdinarization.eventually_strict (r : ℕ) (_hr : 0 < r) :
    ∃ G : ℕ, ∀ g : ℕ, G ≤ g → count g r < count (g+1) r := by sorry
