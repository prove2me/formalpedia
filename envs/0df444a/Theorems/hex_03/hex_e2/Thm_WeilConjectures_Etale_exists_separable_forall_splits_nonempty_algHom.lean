-- Prove2me | Theorems.hex_03.hex_e2.Thm_WeilConjectures_Etale_exists_separable_forall_splits_nonempty_algHom
-- name    : WeilConjectures.Etale.exists_separable_forall_splits_nonempty_algHom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:02.515038+00:00
-- url     : https://prove2.me/theorems/03e2f318-c9d3-552e-a1fd-5bde8c91afea
-- title:
--   A finite separable extension embeds in every field where a fixed separable polynomial splits
-- statement:
--   Let $k\subseteq K\subseteq L$ be fields with $K/k$ algebraic and $L/K$ finite separable. There is a separable polynomial $h\in k[X]$ such that, for every field $M$ over $K$ (compatibly over $k$) in which $h$ splits, there is a $K$-algebra homomorphism $L\to M$.
-- source:
--   Auxiliary lemma of this formalization (standard field theory, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial IntermediateField
universe u v w x

theorem WeilConjectures.Etale.exists_separable_forall_splits_nonempty_algHom (k : Type u) (K : Type v) (L : Type w)
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Algebra.IsAlgebraic k K] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ h : k[X], h.Separable ∧ ∀ (M : Type x) [Field M] [Algebra K M] [Algebra k M]
      [IsScalarTower k K M], (h.map (algebraMap k M)).Splits → Nonempty (L →ₐ[K] M) := by sorry
