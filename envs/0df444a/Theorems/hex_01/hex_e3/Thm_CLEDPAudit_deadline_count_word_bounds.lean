-- Prove2me | Theorems.hex_01.hex_e3.Thm_CLEDPAudit_deadline_count_word_bounds
-- name    : CLEDPAudit.deadline_count_word_bounds
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T13:57:06.882441+00:00
-- url     : https://prove2.me/theorems/01e39b88-b496-5e34-8111-163cf52470f7
-- title:
--   Word-length bounds for partial sums in the deadline dynamic program
-- statement:
--   Fix an n-element poset, an antichain B, and a compatible pattern. For any layer and any destination state, select a subset of predecessor states. At each selected predecessor choose a natural-number partial weight at most its published edge multiplicity. The weighted sum of the predecessor counts has logarithmic word length at most n² + 2 in the published RAM.
--
--   The same bound holds for a sum of terminal counts over any subset of distinct compatible patterns for the fixed poset and antichain.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725, §3.3–3.4 pp. 4–6 (manuscript SHA-256 39412ca809373354a3204902e557fcbbf0ccc309475c4497e8c25ee9ef151825). The proof uses the published deadline-DP definitions and replays the accepted count-identity proof (Prove2Me submission 4c303325-4c9f-4285-9eb7-a4ac7624c1da). Alexander Richard Towell directed the campaign. OpenAI Codex developed and checked the word bounds.

import Mathlib
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
open CountingLinExt33.Main
open scoped BigOperators

namespace CLEDPAudit

theorem deadline_count_word_bounds (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) :
    (∀ (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
        (l : ℕ) (t : DPState n) (S : Finset (DPState n)) (w : DPState n → ℕ),
      (∀ s ∈ S, w s ≤ dpEdge P B g hg s t) →
        MinrankTW.logLen (∑ s ∈ S, dpPaths P B g hg l s * w s) ≤ n * n + 2) ∧
    (∀ S : Finset {g : Fin n → Option (Fin n) // Compatible P B g},
      MinrankTW.logLen (∑ g ∈ S, dpPaths P B g.1 g.2 n (dpTerminal B)) ≤ n * n + 2) := by sorry
end CLEDPAudit
