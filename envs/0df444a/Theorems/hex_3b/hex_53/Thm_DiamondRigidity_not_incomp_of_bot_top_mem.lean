-- Prove2me | Theorems.hex_3b.hex_53.Thm_DiamondRigidity_not_incomp_of_bot_top_mem
-- name    : DiamondRigidity.not_incomp_of_bot_top_mem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:39:10.386394+00:00
-- url     : https://prove2.me/theorems/3b537258-17a7-5d8c-9d92-17874cf6b376
-- title:
--   Not incomp of bot top mem: **Chain Rigidity When Both Extremes Belong to `F`:**
-- statement:
--   **Chain Rigidity When Both Extremes Belong to `F`:**
--     If `F` is diamond-free and contains both `bot` and `top`, no two elements
--     of `F` are incomparable (so `F` is a chain).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.not_incomp_of_bot_top_mem` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L91-L110

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.not_incomp_of_bot_top_mem {α : Type} (P : Poset α) {U F : α → Prop}
    {bot top : α} (hU : ∀ x, F x → U x)
    (hbot_min : ∀ x, U x → P.le bot x) (htop_max : ∀ x, U x → P.le x top)
    (hbotF : F bot) (htopF : F top) (hdf : DiamondFree P F)
    {b c : α} (hbF : F b) (hcF : F c) : ¬ P.Incomp b c := by sorry
