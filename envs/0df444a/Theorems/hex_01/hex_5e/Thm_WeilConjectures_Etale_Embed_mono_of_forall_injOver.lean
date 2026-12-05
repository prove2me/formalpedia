-- Prove2me | Theorems.hex_01.hex_5e.Thm_WeilConjectures_Etale_Embed_mono_of_forall_injOver
-- name    : WeilConjectures.Etale.Embed.mono_of_forall_injOver
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:21:39.39022+00:00
-- url     : https://prove2.me/theorems/015e1671-8c3a-5124-ba6f-516039dd4a48
-- title:
--   A morphism injective on stalks over every point is a monomorphism
-- statement:
--   For a morphism $\varphi:G\to H$ of abelian sheaves on $X_{ét}$ (universe $u$), if for every point $x\in X$ the stalk of $\varphi$ at every geometric point over $x$ is injective, then $\varphi$ is a monomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 29.10 (tag 03PU): a map of étale sheaves is injective, surjective or an isomorphism iff it is so on all stalks at geometric points; a complex is exact iff it is exact on stalks, p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Embed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.Embed.mono_of_forall_injOver {G H : SmallEtaleAbelianSheaf X} (φ : G ⟶ H)
    (h : ∀ x : X, InjOver φ x) : Mono φ := by sorry
