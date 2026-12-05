-- Prove2me | Theorems.hex_13.hex_fc.Thm_WeilConjectures_TraceFormula_Finiteness_eq_LCmap
-- name    : WeilConjectures.TraceFormula.Finiteness.eq_LCmap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T19:14:36.245964+00:00
-- url     : https://prove2.me/theorems/13fcbd0b-60af-50c4-8524-5b5fdf4252d2
-- title:
--   Maps of constant sheaves on a one-point scheme are induced by group maps
-- statement:
--   On a scheme with one point $x_0$, every map $\mathrm{LC}(B)\to\mathrm{LC}(A)$ of sheaves of locally constant functions is induced by the group map obtained by evaluating at $x_0$.
-- source:
--   Auxiliary lemma of this formalization (finiteness of étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_26.hex_c3.Def_WeilConjectures_TraceFormula_FinitenessCdFieldConst

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Scheme.{u}} {A B : Ab.{u + 1}}

theorem WeilConjectures.TraceFormula.Finiteness.eq_LCmap [Subsingleton X] (x₀ : X) (φ : LC (X := X) B ⟶ LC A) :
    φ = LCmap (lcHomAt x₀ φ) := by sorry
