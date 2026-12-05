-- Prove2me | Theorems.hex_37.hex_a0.Thm_WeilConjectures_Etale_EmbedGlobal_exists_finset_of_local_closeds
-- name    : WeilConjectures.Etale.EmbedGlobal.exists_finset_of_local_closeds
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:23.638233+00:00
-- url     : https://prove2.me/theorems/37a0d9e5-43e0-5ee3-bba1-c6f55f6f872e
-- title:
--   On a noetherian quasi-sober space, generization-local properties are covered by finitely many indices
-- statement:
--   Let $X$ be a noetherian quasi-sober topological space and $(P_i)_{i\in\iota}$ predicates on $X$. Suppose every $x$ has an index $i$ and an open neighbourhood $O$ such that $P_i(y)$ holds for all $y\in O$ specializing from $x$. Then finitely many indices suffice: some finite $s$ has, for every $y$, an $i\in s$ with $P_i(y)$.
-- source:
--   Auxiliary lemma of this formalization (topology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X] {ι : Type*}

theorem WeilConjectures.Etale.EmbedGlobal.exists_finset_of_local_closeds (P : ι → X → Prop)
    (h : ∀ x : X, ∃ i, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y → P i y) :
    ∃ s : Finset ι, ∀ y : X, ∃ i ∈ s, P i y := by sorry
