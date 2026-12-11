-- Prove2me | Theorems.hex_09.hex_dc.Thm_DiamondRigidity_not_incomp_below_of_bot_mem
-- name    : DiamondRigidity.not_incomp_below_of_bot_mem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:37:26.760935+00:00
-- url     : https://prove2.me/theorems/09dc8fdf-b063-56aa-82bd-a2da8a1ff5ea
-- title:
--   Not incomp below of bot mem: **Out-Tree Lemma (Rooted Chain Below Every Element):**
-- statement:
--   **Out-Tree Lemma (Rooted Chain Below Every Element):**
--     If `F` is diamond-free and contains a minimum element `bot` of `U`, then
--     for every `d ∈ F`, no two elements `b, c ∈ F` strictly below `d` are incomparable.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.not_incomp_below_of_bot_mem` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L70-L89

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.not_incomp_below_of_bot_mem {α : Type} (P : Poset α) {U F : α → Prop}
    {bot : α} (hU : ∀ x, F x → U x) (hbot_min : ∀ x, U x → P.le bot x)
    (hbotF : F bot) (hdf : DiamondFree P F)
    {b c d : α} (hbF : F b) (hcF : F c) (hdF : F d)
    (hbd : P.lt b d) (hcd : P.lt c d) : ¬ P.Incomp b c := by sorry
