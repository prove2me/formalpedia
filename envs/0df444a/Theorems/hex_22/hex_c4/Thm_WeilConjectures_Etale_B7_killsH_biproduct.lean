-- Prove2me | Theorems.hex_22.hex_c4.Thm_WeilConjectures_Etale_B7_killsH_biproduct
-- name    : WeilConjectures.Etale.B7.killsH_biproduct
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:10:34.722172+00:00
-- url     : https://prove2.me/theorems/22c479e8-5a21-5094-b69a-b200485d86f7
-- title:
--   The killing property is stable under finite direct sums
-- statement:
--   Let $A$ be a ring and $I$ an ideal. If each of finitely many abelian sheaves $f_1,\dots,f_r$ on $(\operatorname{Spec}A)_{ét}$ has the property `KillsH I n` (every class in $H^n(\operatorname{Spec}A/I,f_l|)$ is killed by an injection into a torsion sheaf on $\operatorname{Spec}A$), so does their direct sum.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)
attribute [local instance] WeilConjectures.Etale.B7.hasFiniteBiproducts_smallEtaleAbelianSheaf

theorem WeilConjectures.Etale.B7.killsH_biproduct {n r : ℕ} (f : Fin r → SmallEtaleAbelianSheaf (Spec (CommRingCat.of A)))
    (hf : ∀ l, KillsH I n (f l)) : KillsH I n (⨁ f) := by sorry
