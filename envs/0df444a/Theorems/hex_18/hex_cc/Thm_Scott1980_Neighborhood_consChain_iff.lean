-- Prove2me | Theorems.hex_18.hex_cc.Thm_Scott1980_Neighborhood_consChain_iff
-- name    : Scott1980.Neighborhood.consChain_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:18:21.116136+00:00
-- url     : https://prove2.me/theorems/18ccd019-e5cc-58bc-ba2d-b067be5b2642
-- title:
--   Neighborhood: cons Chain iff
-- statement:
--   **Consistency via the `inter`-chain (choice-free).** A finite index set `js` is consistent — i.e.
--   `⋂{X_j ∣ j ∈ js}` is a neighbourhood — exactly when the always-a-neighbourhood `X_{idxchain js}` sits
--   inside every `X_j` (`j ∈ js`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L294-L305
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L294-L305

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.consChain_iff (js : List ℕ) :
    (∀ j ∈ js, P.X (idxchain P js) ⊆ P.X j) ↔ V.mem (interFrom P V.master js) := by sorry
