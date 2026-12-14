-- Prove2me | Theorems.hex_1d.hex_94.Thm_Alimi2026BMG_theorem_4
-- name    : Alimi2026BMG.theorem_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:59.548841+00:00
-- url     : https://prove2.me/theorems/1d946bc8-4639-5a99-9c3b-b0ac79f63d68
-- title:
--   Theorem 4: price of stability n/2 for one miller and LAU cost q in (1/2, 1)
-- statement:
--   With LAU cost q, 1/2 < q < 1, exactly one miller and at least one baker, some pure Nash equilibrium has welfare 2(1 - q), no pure Nash equilibrium has more, every profile has welfare at most n(1 - q), and all agents meeting at one regular location gives n(1 - q). So the ratio of the optimum to the best equilibrium is n/2.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Theorem 4

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem theorem_4 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq1 : 1 / 2 < q) (hq2 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hM : (univ.filter (fun a => G.isBaker a = false)).card = 1)
    (hB : 1 ≤ (univ.filter (fun a => G.isBaker a = true)).card) :
    (∃ s : A → L, IsPNE G s ∧ welfare G s = 2 * (1 - q)) ∧
      (∀ s : A → L, IsPNE G s → welfare G s ≤ 2 * (1 - q)) ∧
      (∀ s : A → L, welfare G s ≤ (Fintype.card A : ℝ) * (1 - q)) ∧
      welfare G (fun _ => l₀) = (Fintype.card A : ℝ) * (1 - q) := by
  sorry

end Alimi2026BMG
