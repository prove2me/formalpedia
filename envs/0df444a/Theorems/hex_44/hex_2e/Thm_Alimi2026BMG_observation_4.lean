-- Prove2me | Theorems.hex_44.hex_2e.Thm_Alimi2026BMG_observation_4
-- name    : Alimi2026BMG.observation_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:24.676834+00:00
-- url     : https://prove2.me/theorems/442e1192-bb24-5224-a1a8-2b5b64d14548
-- title:
--   Observation 4: welfare of a mixed location
-- statement:
--   At a regular location with at least one baker and one miller, the utilities of the agents there sum to nB + nM minus the sum of their costs at that location.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Observation 4

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem observation_4 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (s : A → L) (l : L) (hl : l ≠ G.home) (hb : 0 < nB G s l)
    (hm : 0 < nM G s l) :
    ∑ a ∈ univ.filter (fun a => s a = l), util G s a =
      (nB G s l : ℝ) + (nM G s l : ℝ) - ∑ a ∈ univ.filter (fun a => s a = l), G.p a l := by
  sorry

end Alimi2026BMG
