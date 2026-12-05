-- Prove2me | Theorems.hex_0b.hex_b3.Thm_WeilConjectures_Etale_restrCartesianMate_id_const
-- name    : WeilConjectures.Etale.restrCartesianMate_id_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:12.542601+00:00
-- url     : https://prove2.me/theorems/0bb35159-a855-585d-988b-64dde48b8604
-- title:
--   The restriction mate of the trivial square on constant sheaves
-- statement:
--   For an open immersion $\sigma':W\to X$, the cartesian square $(\mathrm{id},\mathrm{id},\sigma',\sigma')$ and an abelian group $\Lambda$, the restriction mate of the square at $\Lambda_X$, conjugated by the constant comparisons and $\sigma'^*\cong\text{restriction}$, equals the identification $\mathrm{id}^*\cong\text{restriction}$ followed by the constant comparison of $\mathrm{id}$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Restriction of the trace of affine space to an open section”, which follows SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Theorem 6.2.3 (Var 2, Var 3), p. 263; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 e), (2.9.2)–(2.9.3) and proof, p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_0c.hex_da.Def_WeilConjectures_Etale_TraceFlatSupportCounitMate
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat (restrCartesianMate)
local notation "PB" => smallEtalePullback
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.restrCartesianMate_id_const {W X : Scheme.{0}} (σ' : W ⟶ X) [IsOpenImmersion σ']
    (hj : IsPullback (𝟙 W) (𝟙 W) σ' σ') (Λ : Ab.{1}) :
    (PB (𝟙 W)).map (constIso σ' Λ).inv ≫ (PB (𝟙 W)).map ((restrIsoPullback σ').inv.app (const X Λ)) ≫
        (restrCartesianMate σ' σ' (𝟙 W) (𝟙 W) hj).app (const X Λ) ≫ (restr (𝟙 W)).map (constIso σ' Λ).hom =
      (restrIdIso W).inv.app ((PB (𝟙 W)).obj (const W Λ)) ≫ (restr (𝟙 W)).map (constIso (𝟙 W) Λ).hom := by sorry
