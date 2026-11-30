-- Prove2me | Theorems.hex_46.hex_66.Thm_Montgomery_card_cl_meet_le
-- name    : Montgomery.card_cl_meet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:13:08.492527+00:00
-- url     : https://prove2.me/theorems/46664340-3450-40cf-8f46-90913ae9644c
-- title:
--   Montgomery: card cl meet le
-- statement:
--   The cliques of `cl J` meeting a set `B` with at most `βn` vertices in each part of `J` are at
--   most `#J · β(1 + 2δr) · k_J`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L310-L352
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean#L310-L352

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.card_cl_meet_le {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) (hδr : δ * r ≤ 1 / 2)
    (J : Finset (Fin r)) (B : Finset V) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ∀ l ∈ J, (#{z ∈ B | part z = l} : ℝ) ≤ β * n) :
    (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ) ≤ #J * (β * (1 + 2 * δ * r)) * k G part J := by sorry
