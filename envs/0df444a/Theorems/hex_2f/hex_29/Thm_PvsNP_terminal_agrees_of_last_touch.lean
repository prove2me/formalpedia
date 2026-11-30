-- Prove2me | Theorems.hex_2f.hex_29.Thm_PvsNP_terminal_agrees_of_last_touch
-- name    : PvsNP.terminal_agrees_of_last_touch
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T22:58:19.357013+00:00
-- url     : https://prove2.me/theorems/2f293d60-76f1-4de6-8354-8ad206a85809
-- title:
--   Terminal tape agreement at the last touch of each cell
-- statement:
--   Consider two finite work-tape histories with a common scope of cells allowed to change at each step. For a set of observed cells, suppose their initial values agree and the two histories agree immediately after the last step allowed to change each observed cell. Then both histories agree on all observed cells at the terminal time.
-- source:
--   Original terminal-tape agreement lemma for replay with late randomness.

import Lean.Elab.Tactic.Omega

set_option autoImplicit false

universe u v

theorem PvsNP.terminal_agrees_of_last_touch {Cell : Type u} {Symbol : Type v}
    (scope : Nat → Cell → Bool) (observe : Cell → Prop)
    (source replacement : Nat → Cell → Symbol) (horizon : Nat)
    (initial : ∀ p, observe p → source 0 p = replacement 0 p)
    (outside : ∀ i < horizon, ∀ p, observe p → scope i p = false →
      source (i + 1) p = source i p ∧ replacement (i + 1) p = replacement i p)
    (last : ∀ i < horizon, ∀ p, observe p → scope i p = true →
      (∀ j, i < j → j < horizon → scope j p = false) →
        source (i + 1) p = replacement (i + 1) p) :
    ∀ p, observe p → source horizon p = replacement horizon p := by sorry
