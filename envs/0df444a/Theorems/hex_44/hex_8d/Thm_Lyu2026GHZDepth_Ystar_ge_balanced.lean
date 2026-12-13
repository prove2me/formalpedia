-- Prove2me | Theorems.hex_44.hex_8d.Thm_Lyu2026GHZDepth_Ystar_ge_balanced
-- name    : Lyu2026GHZDepth.Ystar_ge_balanced
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:45.555829+00:00
-- url     : https://prove2.me/theorems/448d1445-8f0b-5a63-b1cc-804f8afee06a
-- title:
--   Y* is at least the number of cuts with both sides of size <= k
-- statement:
--   Y*(N,k) is at least the number of cuts A with |A| <= k and N - |A| <= k.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Supplemental Material Sec. S2

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem Ystar_ge_balanced {N k : ℕ} :
    (((cutReps N).filter (fun A => A.card ≤ k ∧ N - A.card ≤ k)).card : ℝ) ≤ Ystar N k := by
  sorry

end Lyu2026GHZDepth
