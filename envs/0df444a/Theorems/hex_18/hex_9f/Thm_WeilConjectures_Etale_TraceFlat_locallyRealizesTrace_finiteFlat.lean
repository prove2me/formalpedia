-- Prove2me | Theorems.hex_18.hex_9f.Thm_WeilConjectures_Etale_TraceFlat_locallyRealizesTrace_finiteFlat
-- name    : WeilConjectures.Etale.TraceFlat.locallyRealizesTrace_finiteFlat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:37.488827+00:00
-- url     : https://prove2.me/theorems/189f8510-4316-522b-b8ce-51acb4ff1e3b
-- title:
--   A finite flat morphism locally realizes its trace
-- statement:
--   For $f:X\to Y$ finite, flat and of finite presentation (universe $0$) and every abelian sheaf $F$ on $Y_{ét}$, every section of $f_*f^{*}F$ has, near each point, a trace section.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Théorème 6.2.3: trace morphism $\mathrm{Tr}_f:f_!f^*F\to F$ for quasi-finite separated flat morphisms of finite presentation, functorial, compatible with base change and composition, p. 270 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  (F : SmallEtaleAbelianSheaf Y)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.locallyRealizesTrace_finiteFlat : LocallyRealizesTrace f F := by sorry
