-- Prove2me | Theorems.hex_20.hex_2f.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativeTrace_eq
-- name    : WeilConjectures.PoincareDuality.TraceFK.refinementRelativeTrace_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:06:08.397153+00:00
-- url     : https://prove2.me/theorems/202f2b48-a890-5214-8a2b-0c8a9a5ea459
-- title:
--   The supported trace is invariant under refinement
-- statement:
--   Here $j:U\to P$, $j':U\to Q$ are open immersions and $r:P\to Q$ a refinement with $j'=j\circ r$ (pullback square), over $p:Q\to Y$. For finite $p$, $r$ and flat models, the refinement comparison followed by the supported trace of $j$, $r\circ p$ is the supported trace of $j'$, $p$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Mathlib
import Definitions.hex_19.hex_97.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativePush

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.refinementRelativeTrace_eq [IsFinite p] [IsFinite r]
    [Flat (j ≫ (r ≫ p))] [LocallyOfFinitePresentation (j ≫ (r ≫ p))]
    [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)] :
    refinementRelativePushMap j j' h p F ≫ (supportedTrace j (r ≫ p)).app F =
      (supportedTrace j' p).app F := by sorry
