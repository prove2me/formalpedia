-- Prove2me | Theorems.hex_3d.hex_c6.Thm_UnconditionalPebbling_prop_4_2_indep_potential_step
-- name    : UnconditionalPebbling.prop_4_2_indep_potential_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:56:09.53231+00:00
-- url     : https://prove2.me/theorems/3dc66f0a-4454-59e1-a68b-d3f0d88602d2
-- title:
--   Prop 4 2 indep potential step: **Proposition 4.2(a1) (Exact Step Law for `W_I`):**
-- statement:
--   **Proposition 4.2(a1) (Exact Step Law for `W_I`):**
--       For ANY independent set `I` in ANY graph `G`:
--       - Every move `I → V \ I` conserves `W_I` (`Δ = 0`),
--       - Every move `V \ I → I` decreases `W_I` by `3`,
--       - Every move `V \ I → V \ I` decreases `W_I` by `2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnconditionalPebbling.prop_4_2_indep_potential_step` from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L799-L829

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.prop_4_2_indep_potential_step {n : Nat} {G : SimpleGraph n}
    (I : Nat → Bool) (hind : ∀ u v, u < n → v < n → G.adj u v → I u = true → I v = false)
    {c c' : Config} (hs : PebStep G c c') :
    (I hs.u = true ∧ indepWeight n I c' = indepWeight n I c) ∨
    (I hs.u = false ∧ I hs.v = true ∧ indepWeight n I c' + 3 = indepWeight n I c) ∨
    (I hs.u = false ∧ I hs.v = false ∧ indepWeight n I c' + 2 = indepWeight n I c) := by sorry
