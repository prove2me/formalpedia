-- Prove2me | Theorems.hex_30.hex_0e.Thm_SymQStab_Nine_slab31LargeW1
-- name    : SymQStab.Nine.slab31LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:31.270997+00:00
-- url     : https://prove2.me/theorems/300ec788-4dda-5640-8e57-7346ebea06b1
-- title:
--   Slab 31 (189 / 250, 389 / 500) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $31$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[189 / 250,389 / 500]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab31` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab31LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 189 / 250 ≤ ρ → ρ ≤ 389 / 500 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
