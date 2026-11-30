-- Prove2me | Theorems.hex_46.hex_bc.Thm_Scott1980_Neighborhood_e_apply_iSupDirected_fixed
-- name    : Scott1980.Neighborhood.e_apply_iSupDirected_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:58:13.350566+00:00
-- url     : https://prove2.me/theorems/46bc680e-e7ca-561b-838e-4cc547ed85ae
-- title:
--   Neighborhood: e apply i Sup Directed fixed
-- statement:
--   **`e` distributes over directed sups of `a`-fixed families.** `Fix(a)` is not itself a
--   `NeighborhoodSystem.Element` type, so this is proved directly by antisymmetry (rather than via a
--   generic "order isos preserve directed sups" lemma): both inequalities reduce to `le_iSupDirected`/
--   `iSupDirected_le` on the `E`- and `F`-sides plus monotonicity of `e`/`e.symm`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L313-L334
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L313-L334

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}
variable {β : Type u} {F : NeighborhoodSystem β} (e : FixSet a ≃o F.Element)

theorem Scott1980.Neighborhood.e_apply_iSupDirected_fixed {I : Type u} [Nonempty I] (d : I → E.Element)
    (hdir : ∀ i j, ∃ k, d i ≤ d k ∧ d j ≤ d k) (hfix : ∀ i, a.toElementMap (d i) = d i)
    (hSfix : a.toElementMap (iSupDirected d hdir) = iSupDirected d hdir)
    (hdir' : ∀ i j : I, ∃ k, e ⟨d i, hfix i⟩ ≤ e ⟨d k, hfix k⟩ ∧
      e ⟨d j, hfix j⟩ ≤ e ⟨d k, hfix k⟩) :
    e ⟨iSupDirected d hdir, hSfix⟩ = iSupDirected (fun i => e ⟨d i, hfix i⟩) hdir' := by sorry
