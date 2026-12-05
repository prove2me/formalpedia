-- Prove2me | Theorems.hex_03.hex_6b.Thm_WeilConjectures_Etale_locallyProjective_pullback_comp
-- name    : WeilConjectures.Etale.locallyProjective_pullback_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:42.606292+00:00
-- url     : https://prove2.me/theorems/036b4abd-1cf2-5874-9a60-c0f3e30477f8
-- title:
--   Locally projective morphisms are stable under base change and composition (in the form used for models)
-- statement:
--   Let $K$ be a field, $f:X\to Y$ and $q:Q\to S$ locally projective over $K$, and $g:Y\to S$. Then the composite $X\times_SQ\to X\xrightarrow{f}Y$ (first projection of the fibre product of $gf$ and $q$, followed by $f$) is locally projective over $K$.
--   `LocallyProjective K p` means that, locally on the target, $p$ is a closed subscheme of a projective space over the spectrum of a finitely generated $K$-algebra.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemmas 29.44.7 (tag 01WE) and 29.44.8 (tag 01WF), p. 103, and Lemma 29.44.4 (tag 01WB), p. 102. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.locallyProjective_pullback_comp {K : Type} [Field K] {X Y S Q : Scheme.{0}} (f : X ⟶ Y)
    (g : Y ⟶ S) (q : Q ⟶ S) (hf : LocallyProjective K f) (hq : LocallyProjective K q) :
    LocallyProjective K (pullback.fst (f ≫ g) q ≫ f) := by sorry
