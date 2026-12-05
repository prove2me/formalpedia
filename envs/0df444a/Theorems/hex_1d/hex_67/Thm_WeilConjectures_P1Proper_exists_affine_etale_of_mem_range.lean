-- Prove2me | Theorems.hex_1d.hex_67.Thm_WeilConjectures_P1Proper_exists_affine_etale_of_mem_range
-- name    : WeilConjectures.P1Proper.exists_affine_etale_of_mem_range
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:35:05.431532+00:00
-- url     : https://prove2.me/theorems/1d67d356-d5f3-58a3-8447-b29bc77fc5cb
-- title:
--   Affine charts for the étaleness of a finite morphism over thickenings
-- statement:
--   In the setting of `etale_of_forall_etale_pullback_truncSpec`, every point of $U\times_X X_0$ has affine open neighbourhoods $W\subseteq U$, $V\subseteq X$ with $W\subseteq G^{-1}(V)$ on which the algebraic étaleness criterion applies.
-- source:
--   Auxiliary lemma of this formalization (algebraization, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_b3.Def_WeilConjectures_P1Proper_AdicTruncations

open WeilConjectures
open WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

theorem WeilConjectures.P1Proper.exists_affine_etale_of_mem_range
    (hG : ∀ n : ℕ, Etale (pullback.snd G (pullback.fst f (truncSpec R I n))))
    (w : ↥(pullback G (pullback.fst f (truncSpec R I 0)))) :
    ∃ (V : X.affineOpens) (W : U.affineOpens)
      (_ : pullback.fst G (pullback.fst f (truncSpec R I 0)) w ∈ W.1) (e : W.1 ≤ G ⁻¹ᵁ V.1),
      (G.appLE V W e).hom.Etale := by sorry
