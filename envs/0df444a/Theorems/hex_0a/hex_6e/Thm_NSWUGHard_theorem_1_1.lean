-- Prove2me | Theorems.hex_0a.hex_6e.Thm_NSWUGHard_theorem_1_1
-- name    : NSWUGHard.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:35.986469+00:00
-- url     : https://prove2.me/theorems/0a6ecb7d-8d56-58d9-8ac1-0e96d10ca7c7
-- title:
--   Theorem 1.1 — UG-hardness of approximating max Nash welfare within ∛(81/65) − ε
-- statement:
--   Assuming the Unique Games Conjecture (Conjecture 2.1), for every real $\varepsilon>0$ it is NP-hard to approximate the max Nash welfare of indivisible-goods instances with additive (nonnegative, rational) valuations by a factor better than $\sqrt[3]{81/65}-\varepsilon\approx1.0761$: there are constants $C,S$ with $S>0$ and $C\ge(\sqrt[3]{81/65}-\varepsilon)S$ such that distinguishing instances with $\mathrm{OPT}_{\mathrm{NSW}}\ge C\,n^{-1/3}$ from instances with $\mathrm{OPT}_{\mathrm{NSW}}\le S\,n^{-1/3}$ ($n$ the number of agents) is NP-hard.
--
--   Differences from the source:
--   - reading: "assuming the unique games conjecture" → hypothesis UGC = Conjecture 2.1 as printed on p. 8 (bi-regular graphs, YES with (1 − δ)|A| fully satisfied left nodes, NO with < δ fraction satisfiable); reason: this is the version of the conjecture the paper states and uses
--   - reading: "NP-hard to approximate the max Nash welfare by a factor better than ∛(81/65) − ε" → NP-hardness of the gap problem OPT_NSW ≥ C·n^{-1/3} versus OPT_NSW ≤ S·n^{-1/3} with S > 0 and C ≥ (∛(81/65) − ε)·S; reason: this is what the proof (p. 19) establishes ("NP-hard for an approximation algorithm to do better than NSW(X+)/NSW(X−)", both scaling as n^{-1/3}); an algorithm with a better ratio would decide the gap problem
--   - encoding: NP-hardness, instances with rational values → PromiseNPHard: Karp reductions from every NP language (published CookPvsNP one-tape machines) into binary encodings of instances with nonnegative rational data; reason: standard formalization of "NP-hard to distinguish"; same instances
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Theorem 1.1, p. 3 (PDF 3); restated p. 19

import Mathlib
import Definitions.hex_26.hex_4a.Def_NSWUGHard_Approx
import Definitions.hex_6c.hex_98.Def_NSWUGHard_UGC

noncomputable section
open Classical

namespace NSWUGHard

/-- **Theorem 1.1** (arXiv:2605.27098v2, p. 3). Assuming the Unique Games Conjecture
(Conjecture 2.1), for every `ε > 0` it is NP-hard to approximate the max Nash welfare of additive
(nonnegative, rational) instances by a factor better than `∛(81/65) − ε`: there are constants
`C ≥ (∛(81/65) − ε)·S` and `S > 0` such that distinguishing `OPT_NSW ≥ C·n^{-1/3}` from
`OPT_NSW ≤ S·n^{-1/3}` is NP-hard. -/
theorem theorem_1_1 (hUGC : UGC) (ε : ℝ) (hε : 0 < ε) :
    NSWHardToApprox ((81 / 65 : ℝ) ^ ((1 : ℝ) / 3) - ε) := by sorry

end NSWUGHard
