-- Prove2me | Theorems.hex_10.hex_be.Thm_Scott1980_Neighborhood_theorem_8_8_a
-- name    : Scott1980.Neighborhood.theorem_8_8_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:16:49.691791+00:00
-- url     : https://prove2.me/theorems/10be1ba7-32d9-5b88-90a7-76bc25b1bbb3
-- title:
--   Neighborhood: theorem 8 8 a
-- statement:
--   **First sentence of Theorem 8.8 (Scott 1981, PRG-19, Lecture VIII).** `𝒰` is universal: every *countable*
--   neighbourhood system `D` embeds, up to isomorphism, as a subsystem of `𝒰`.
--
--   The enumeration `e` is built from any surjection `f : ℕ → {S // D.mem S}` (`exists_surjective_nat`,
--   using `Countable`/`Nonempty` — the only place `Classical.choice` enters, since neither hypothesis is
--   data), shifted by one and patched at `0` to enforce Scott's convention `X₀ = Δ`. Everything else —
--   `idxSet`'s "separated" reindexing, the `Yidx`/transfer apparatus of `Theorem88.lean`, and the
--   `DprimeU`/`domainIso` machinery above — is then assembled directly.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L343-L364
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L343-L364

import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Data.Countable.Defs
import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.theorem_8_8_a.{u} {α : Type u} (D : NeighborhoodSystem α)
    [Countable {S : Set α // D.mem S}] :
    ∃ D' : NeighborhoodSystem ℚ, (D ≅ᴰ D') ∧ (D' ◁ U) := by sorry
