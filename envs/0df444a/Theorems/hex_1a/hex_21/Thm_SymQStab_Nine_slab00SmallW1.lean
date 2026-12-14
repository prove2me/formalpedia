-- Prove2me | Theorems.hex_1a.hex_21.Thm_SymQStab_Nine_slab00SmallW1
-- name    : SymQStab.Nine.slab00SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:47.914739+00:00
-- url     : https://prove2.me/theorems/1a217b1f-4901-57cc-98b8-522e32cd16af
-- title:
--   Slab 00 (3 / 20,1 / 4) small $W_1$
-- statement:
--   ## Interior slab $00$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[3 / 20,1 / 4]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab00SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 3 / 20 ≤ ρ → ρ ≤ 1 / 4 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
