-- Prove2me | Theorems.hex_1b.hex_ac.Thm_SymQStab_Nine_slab33SmallW1
-- name    : SymQStab.Nine.slab33SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:22.645891+00:00
-- url     : https://prove2.me/theorems/1bac74dc-13fa-599d-84c0-76dc5f8a2f74
-- title:
--   Slab 33 (4 / 5, 41 / 50) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $33$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[4 / 5,41 / 50]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab33` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab33SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 4 / 5 ≤ ρ → ρ ≤ 41 / 50 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
