-- Prove2me | Theorems.hex_0a.hex_65.Thm_SymQStab_Nine_slab34SmallW1
-- name    : SymQStab.Nine.slab34SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:52.01656+00:00
-- url     : https://prove2.me/theorems/0a65a62f-9b3a-5474-9606-e2cea9fbf154
-- title:
--   Slab 34 (41 / 50,17 / 20) small $W_1$
-- statement:
--   ## Interior slab $34$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[41 / 50,17 / 20]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab34SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 41 / 50 ≤ ρ → ρ ≤ 17 / 20 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
