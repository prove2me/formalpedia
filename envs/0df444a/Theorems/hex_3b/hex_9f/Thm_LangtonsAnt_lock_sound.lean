-- Prove2me | Theorems.hex_3b.hex_9f.Thm_LangtonsAnt_lock_sound
-- name    : LangtonsAnt.lock_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:37.861786+00:00
-- url     : https://prove2.me/theorems/3b9fcc91-39c7-5976-9fe8-d7c7de77d661
-- title:
--   Soundness of lockstep bitmask drift verification
-- statement:
--   For any $n \in \mathbb{N}$ and computable states $a, b, a' : \mathrm{BState}$, suppose $\mathrm{lock}(n, a, b) = \mathrm{some}\; a'$ (confirming before each of the $n$ steps that both keys satisfy $\mathrm{Interior}$ and $b.\mathrm{key} + 514 = a.\mathrm{key}$) and $\mathrm{Clean}(a.\mathrm{grid})$. Then running $a.\mathrm{abs}$ for $n$ steps yields $a'.\mathrm{abs}$ with a clean grid, and at every step $j < n$ the second ant's position is shifted by $(-2, -2)$ relative to the first:
--
--   $$\bigl(\mathrm{run}(n, a.\mathrm{abs}) = a'.\mathrm{abs} \;\land\; \mathrm{Clean}(a'.\mathrm{grid})\bigr) \;\land\; \forall j < n,\; (\mathrm{run}(j, b.\mathrm{abs})).\mathrm{pos} = (\mathrm{run}(j, a.\mathrm{abs})).\mathrm{pos} + (-2, -2).$$
--
--   This bridges the finite onset window between step $9{,}976$ and the step-$10{,}504$ highway certificate in the blank-grid proof.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Bitmask` (lines 213–241).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Bitmask.lean#L213-L241

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
open LangtonsAnt

theorem LangtonsAnt.lock_sound : ∀ (n : Nat) (a b a' : BState), lock n a b = some a' → Clean a.grid →
    (run n a.abs = a'.abs ∧ Clean a'.grid) ∧
    ∀ j, j < n → (run j b.abs).pos = (run j a.abs).pos + ⟨-2, -2⟩ := by sorry
