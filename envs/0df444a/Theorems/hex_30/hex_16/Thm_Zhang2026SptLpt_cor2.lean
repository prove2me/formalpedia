-- Prove2me | Theorems.hex_30.hex_16.Thm_Zhang2026SptLpt_cor2
-- name    : Zhang2026SptLpt.cor2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:03.592342+00:00
-- url     : https://prove2.me/theorems/3016f709-0ae6-5d0f-ac37-60c2fda32ace
-- title:
--   Corollary 2: L_F <= PoA_Cmax <= U_T
-- statement:
--   For strictly increasing positive speeds and 1 <= h < m, L_F(s,h) is a lower bound and U_T(s,h) an upper bound for the makespan PoA.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 5, Corollary 2

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem cor2 (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) :
    LowerCmax s h (LF s h hh hhm) ∧ UpperCmax s h (UT s h (by omega)) := by
  sorry

end Zhang2026SptLpt
