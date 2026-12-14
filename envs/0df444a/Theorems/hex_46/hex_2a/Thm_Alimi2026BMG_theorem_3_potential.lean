-- Prove2me | Theorems.hex_46.hex_2a.Thm_Alimi2026BMG_theorem_3_potential
-- name    : Alimi2026BMG.theorem_3_potential
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:12.361343+00:00
-- url     : https://prove2.me/theorems/462a5cdc-c85c-5c02-b644-dac1e5aeaab0
-- title:
--   Theorem 3 (potential): improving moves strictly increase Phi' in location-uniform games
-- statement:
--   If every agent a pays the same cost c a at all regular locations, then every improving move strictly increases the potential Phi'(s) = sum over regular locations of log C(nB + nM, nB) minus the sum of log(1 + c a) over agents away from home.
-- source:
--   M. Alimi, M. de la Haye, P. Lenzner, S. Schierreich, A. Skopalik, M. Wunderlich, Bakers and Millers with Participation Costs, arXiv:2612.15868 (2026), Theorem 3 and its proof

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib

namespace Alimi2026BMG

open Finset

theorem theorem_3_potential {A L : Type*} [Fintype A] [DecidableEq A] [Fintype L]
    [DecidableEq L] (G : BMG A L) (c : A → ℝ) (hG : ValidCosts G)
    (hLU : IsLocationUniformWith G c) (s : A → L) (a : A) (l : L)
    (himp : IsImproving G s a l) :
    potentialLU G c s < potentialLU G c (Function.update s a l) := by
  sorry

end Alimi2026BMG
