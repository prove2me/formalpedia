-- Prove2me | Theorems.hex_24.hex_c4.Thm_SymQStab_Nine_slab28SmallW1
-- name    : SymQStab.Nine.slab28SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:27.901836+00:00
-- url     : https://prove2.me/theorems/24c46933-6be3-5514-be76-a44005bb1b95
-- title:
--   Slab 28 (71 / 100, 723 / 1000) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $28$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[71 / 100,723 / 1000]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab28` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab28SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 71 / 100 ≤ ρ → ρ ≤ 723 / 1000 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
