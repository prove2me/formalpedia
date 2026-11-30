-- Prove2me | Theorems.hex_33.hex_e7.Thm_Scott1980_Neighborhood_smashPaired_isComputable
-- name    : Scott1980.Neighborhood.smashPaired_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:21:43.637142+00:00
-- url     : https://prove2.me/theorems/33e74362-0e62-51f5-8f69-2c53530d58b3
-- title:
--   Neighborhood: smash Paired is Computable
-- statement:
--   **The strict pairing `⟨a, b⟩⊗` is computable.** `Zₙ ⟨a,b⟩⊗ (smashEnum m) ↔` either `m` improper
--   (the codomain master absorbs) or `m` proper together with `a`'s and `b`'s r.e. relations on the
--   (raw) codomain coordinate indices — an `∨`/`∧` of r.e. predicates and the codomain properness tests.
--   No effective-index bridge is needed: the proper branch reads `smashEnum`'s raw factors directly.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L705-L739
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L705-L739

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {P₀ P₁}
variable (P₀ P₁)

theorem Scott1980.Neighborhood.smashPaired_isComputable {V₂ : NeighborhoodSystem γ} (P₂ : ComputablePresentation V₂)
    {a : ApproximableMap V₂ V₀} {b : ApproximableMap V₂ V₁}
    (ha : IsComputableMapS P₂.toScott P₀.toScott a)
    (hb : IsComputableMapS P₂.toScott P₁.toScott b) :
    IsComputableMapS P₂.toScott (smashPresentation P₀ P₁) (smashPaired a b) := by sorry
