-- Prove2me | Theorems.hex_41.hex_75.Thm_WeilConjectures_Etale_TraceFlat_exists_neighbourhood_in_open
-- name    : WeilConjectures.Etale.TraceFlat.exists_neighbourhood_in_open
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:18.347482+00:00
-- url     : https://prove2.me/theorems/4175aa0e-5bd3-5096-81e1-ebba17adb532
-- title:
--   Étale neighbourhoods of a point of an open can be shrunk into it
-- statement:
--   Let $j:U\to P$ be an open immersion (universe $0$) and $t$ a geometric point of $P$ with separably closed field lying in $j(U)$. Every étale neighbourhood $W$ of $t$ has a refinement $W'\to W$ through which $t$ still lifts and whose image lies in $j(U)$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.exists_neighbourhood_in_open {K : Type} [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ P) (ht : t default ∈ Set.range j)
    (W : P.Etale) (w : (Scheme.pointSmallEtale t).fiber.obj W) :
    ∃ (W' : P.Etale) (k : W' ⟶ W) (w' : (Scheme.pointSmallEtale t).fiber.obj W'),
      (Scheme.pointSmallEtale t).fiber.map k w' = w ∧
      Set.range W'.hom ⊆ Set.range j := by sorry
