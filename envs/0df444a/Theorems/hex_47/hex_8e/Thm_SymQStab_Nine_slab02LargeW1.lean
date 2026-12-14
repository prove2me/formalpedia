-- Prove2me | Theorems.hex_47.hex_8e.Thm_SymQStab_Nine_slab02LargeW1
-- name    : SymQStab.Nine.slab02LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:52.103308+00:00
-- url     : https://prove2.me/theorems/478ecf9b-ace0-5d27-a4f8-114f521c377f
-- title:
--   Slab 02 (17 / 50,2 / 5) large $W_1$
-- statement:
--   ## Interior slab $02$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[17 / 50,2 / 5]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab02LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 17 / 50 ≤ ρ → ρ ≤ 2 / 5 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
