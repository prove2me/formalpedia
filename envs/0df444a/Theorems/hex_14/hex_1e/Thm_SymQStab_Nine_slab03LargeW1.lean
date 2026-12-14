-- Prove2me | Theorems.hex_14.hex_1e.Thm_SymQStab_Nine_slab03LargeW1
-- name    : SymQStab.Nine.slab03LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:08.52669+00:00
-- url     : https://prove2.me/theorems/141eb774-10a9-5828-9bc3-99fa3b464678
-- title:
--   Slab 03 (2 / 5, 93 / 200) strict inequality, large $W_1$
-- statement:
--   ## Interior slab $03$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[2 / 5,93 / 200]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab03` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab03LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 2 / 5 ≤ ρ → ρ ≤ 93 / 200 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
