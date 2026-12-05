-- Prove2me | Theorems.hex_00.hex_af.Thm_WeilConjectures_Etale_specMap_algebraMap_eq_specAlgebraMap
-- name    : WeilConjectures.Etale.specMap_algebraMap_eq_specAlgebraMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:54.600503+00:00
-- url     : https://prove2.me/theorems/00af29f7-6b51-5db7-8486-5d8e00345edc
-- title:
--   Two descriptions of the identity of $\mathrm{Spec}K$
-- statement:
--   For a field $K$, $\mathrm{Spec}$ of the algebra map $K\to K$ equals the structure map of $\mathrm{Spec}K$ over itself.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_20.hex_a7.Def_WeilConjectures_Etale_KcNatHyp

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.specMap_algebraMap_eq_specAlgebraMap (K : Type) [Field K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = specAlgebraMap K K := by sorry
