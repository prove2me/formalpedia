-- Prove2me | Theorems.hex_0c.hex_39.Thm_WeilConjectures_Etale_shriek_generator_leray_level_diagram
-- name    : WeilConjectures.Etale.shriek_generator_leray_level_diagram
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:08.942901+00:00
-- url     : https://prove2.me/theorems/0c391e6a-cd6d-589a-b76d-a3174aae0b5d
-- title:
--   The generators form a diagram of torsion levels
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For an étale $j:V\to U$, the diagram $\nu\mapsto\Lambda_j=j_!j^*\mathbb Z/\ell^{\nu+1}$ (in degree $0$ of $D^+(U_{\mathrm{et}})$) is a Leray level diagram: each term is isomorphic to the image of an object of $D^+$ of sheaves of $\mathbb Z/n$-modules for some $n\neq 0$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriek_generator_leray_level_diagram
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {U V : Scheme.{0}}
    (j : V ⟶ U) [hj : Etale j] :
    LerayLevelDiagram
      (CurveTr.Dsh ℓ U ⋙ restr j ⋙ shriekSh j ⋙
        DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0) := by sorry
