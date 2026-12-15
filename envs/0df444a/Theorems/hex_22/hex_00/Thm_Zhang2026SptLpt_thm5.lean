-- Prove2me | Theorems.hex_22.hex_00.Thm_Zhang2026SptLpt_thm5
-- name    : Zhang2026SptLpt.thm5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:16.11131+00:00
-- url     : https://prove2.me/theorems/2200ea13-10de-5d42-9c45-4e3854f98b5e
-- title:
--   Theorem 5: PoA_F >= S/S_H
-- statement:
--   For nondecreasing positive speeds and 1 <= h < m, the total-completion-time PoA is at least S/S_H, where S is the total speed and S_H the total SPT speed.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.1, Theorem 5

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem thm5 (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) :
    LowerF s h ((∑ i, s i) / ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) := by
  sorry

end Zhang2026SptLpt
