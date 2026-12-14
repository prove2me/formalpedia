-- Prove2me | Theorems.hex_2d.hex_7a.Thm_SymQStab_Nine_slab35LargeW1
-- name    : SymQStab.Nine.slab35LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:50.563251+00:00
-- url     : https://prove2.me/theorems/2d7afd49-5c3b-55fc-a2e7-6d59f4f24c30
-- title:
--   Slab 35 (17 / 20,9 / 10) large $W_1$
-- statement:
--   ## Interior slab $35$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[17 / 20,9 / 10]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab35LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 17 / 20 ≤ ρ → ρ ≤ 9 / 10 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
