-- Prove2me | Theorems.hex_32.hex_c3.Thm_SymQStab_Nine_slab01LargeW1
-- name    : SymQStab.Nine.slab01LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:51.741942+00:00
-- url     : https://prove2.me/theorems/32c3d0e5-079a-52dd-9cc5-0482128218da
-- title:
--   Slab 01 (1 / 4,17 / 50) large $W_1$
-- statement:
--   ## Interior slab $01$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[1 / 4,17 / 50]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab01LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 1 / 4 ≤ ρ → ρ ≤ 17 / 50 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
