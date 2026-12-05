-- Prove2me | Theorems.hex_34.hex_ce.Thm_WeilConjectures_Etale_constEnd_eq_map_of_connected
-- name    : WeilConjectures.Etale.constEnd_eq_map_of_connected
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:43.103159+00:00
-- url     : https://prove2.me/theorems/34ce4df2-2dc4-5a3a-8c6b-daadf1779989
-- title:
--   Endomorphisms of a constant sheaf on a connected scheme are constant
-- statement:
--   On a connected scheme $X$, every endomorphism of the constant abelian étale sheaf $A_X$ is induced by an endomorphism $a$ of the group $A$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.8 and 2.8.2, p. 357 (a connected algebraic group acting on $E^d_S$ acts trivially on these sheaves); No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.constEnd_eq_map_of_connected (X : Scheme.{0}) [ConnectedSpace X] (A : Ab.{1})
    (α : const X A ⟶ const X A) :
    ∃ a : A ⟶ A, α = (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map a := by sorry
