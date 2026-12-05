-- Prove2me | Theorems.hex_05.hex_6b.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponent_range_comp_reduction
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_range_comp_reduction
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:44.417512+00:00
-- url     : https://prove2.me/theorems/056bb283-05fd-54ef-a927-f4232119bd88
-- title:
--   The image of a normalized component is the closure of the component
-- statement:
--   For normalized components $N$ of $(j,p)$ and an irreducible component $i$ of $X$, the image of $N_i\to P_{\mathrm{red}}\to P$ is the closure of $j(i)$ in $P$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.55.5 (tag 035Q), p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem WeilConjectures.CurveTrace.Nonreduced.normalizedComponent_range_comp_reduction
    {k : Type} [Field k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    (i : irreducibleComponents X) :
    Set.range (N.map i ≫ reductionInclusion P) = closure (j '' (i : Set X)) := by sorry
