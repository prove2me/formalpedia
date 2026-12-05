-- Prove2me | Theorems.hex_0e.hex_f2.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_exists_eq_zero_of_stalks
-- name    : WeilConjectures.PoincareDuality.FundSuccOneNbhd.exists_eq_zero_of_stalks
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:09.630211+00:00
-- url     : https://prove2.me/theorems/0ef2324e-aced-5bd7-8779-bea358b3ce0e
-- title:
--   Vanishing of maps from a constructible sheaf through stalks
-- statement:
--   On a noetherian $S$, if a family of maps from a constructible torsion sheaf $M$ vanishes on each stalk at some index, a single index works everywhere.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale TopologicalSpace
variable {S : Scheme.{0}}

theorem WeilConjectures.PoincareDuality.FundSuccOneNbhd.exists_eq_zero_of_stalks [NoetherianSpace S] {ι : Type*} [Nonempty ι]
    {M : SmallEtaleAbelianSheaf S} (hM : IsConstructibleTorsion M)
    (N : ι → SmallEtaleAbelianSheaf S) (hN : ∀ i, IsConstructibleTorsion (N i))
    (u : ∀ i, N i ⟶ M)
    (hdir : ∀ i j, ∃ k, (∃ v : N k ⟶ N i, v ≫ u i = u k) ∧ ∃ w : N k ⟶ N j, w ≫ u j = u k)
    (hst : ∀ (t : S) (x : (sf (Scheme.pointSmallEtale (geomPt S t))).obj M),
      (∀ i, x ∈ Set.range ((sf (Scheme.pointSmallEtale (geomPt S t))).map (u i)).hom) → x = 0) :
    ∃ i, u i = 0 := by sorry
