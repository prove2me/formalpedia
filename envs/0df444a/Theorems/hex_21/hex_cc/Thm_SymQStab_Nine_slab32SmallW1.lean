-- Prove2me | Theorems.hex_21.hex_cc.Thm_SymQStab_Nine_slab32SmallW1
-- name    : SymQStab.Nine.slab32SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:22.505985+00:00
-- url     : https://prove2.me/theorems/21cc30dd-a392-562b-947a-fe986dc7ed96
-- title:
--   Slab 32 (389 / 500, 4 / 5) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $32$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[389 / 500,4 / 5]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab32` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab32SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 389 / 500 ≤ ρ → ρ ≤ 4 / 5 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
