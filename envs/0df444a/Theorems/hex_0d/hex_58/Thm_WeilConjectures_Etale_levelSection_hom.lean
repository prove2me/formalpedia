-- Prove2me | Theorems.hex_0d.hex_58.Thm_WeilConjectures_Etale_levelSection_hom
-- name    : WeilConjectures.Etale.levelSection_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:57.659384+00:00
-- url     : https://prove2.me/theorems/0d58e398-6558-52aa-a8f3-af789a5d9b73
-- title:
--   Level sections are sections
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. Each level section $U_m\to E$ followed by $E\to U$ is the inclusion $U_m\to U$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_e6.hex_23.Def_WeilConjectures_Etale_LevelSectionRestrictDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra
variable {A : Type} [CommRing A]

theorem WeilConjectures.Etale.levelSection_hom (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r m : ℕ) (e : Trivialization U E r m) (i : Fin r) :
    levelSection U E r m e i ≫ E.hom = levelInclusion U m := by sorry
