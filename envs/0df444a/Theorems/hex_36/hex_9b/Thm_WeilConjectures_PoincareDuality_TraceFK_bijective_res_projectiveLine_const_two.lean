-- Prove2me | Theorems.hex_36.hex_9b.Thm_WeilConjectures_PoincareDuality_TraceFK_bijective_res_projectiveLine_const_two
-- name    : WeilConjectures.PoincareDuality.TraceFK.bijective_res_projectiveLine_const_two
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:26.984422+00:00
-- url     : https://prove2.me/theorems/369b009d-689b-564c-a744-878227177b24
-- title:
--   H² of the projective line is invariant under field extension
-- statement:
--   For algebraically closed $K\subset L$ and $m$ invertible, restriction $H^2(\mathbb P^1_K,\mathbb Z/m)\toH^2(\mathbb P^1_L,\mathbb Z/m)$ is bijective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.bijective_res_projectiveLine_const_two {K L : Type} [Field K] [Field L]
    [IsAlgClosed K] [IsAlgClosed L] {ρ : K →+* L} {g : P1 L ⟶ P1 K}
    (hP : IsPullback g (P1.π L) (P1.π K) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] (hm : (m : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    Function.Bijective (res g (constZN (P1 K) m) 2) := by sorry
