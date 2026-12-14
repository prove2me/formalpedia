-- Prove2me | Theorems.hex_42.hex_70.Thm_SymQStab_Nine_slab24SmallW1
-- name    : SymQStab.Nine.slab24SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:18.440325+00:00
-- url     : https://prove2.me/theorems/42700387-9620-5b57-83c0-5d0e171581f8
-- title:
--   Slab 24 (669 / 1000, 169 / 250) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $24$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[669 / 1000,169 / 250]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab24` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab24SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 669 / 1000 ≤ ρ → ρ ≤ 169 / 250 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
