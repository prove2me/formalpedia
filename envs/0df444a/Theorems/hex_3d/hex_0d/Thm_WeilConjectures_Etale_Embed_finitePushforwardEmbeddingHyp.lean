-- Prove2me | Theorems.hex_3d.hex_0d.Thm_WeilConjectures_Etale_Embed_finitePushforwardEmbeddingHyp
-- name    : WeilConjectures.Etale.Embed.finitePushforwardEmbeddingHyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:05.232543+00:00
-- url     : https://prove2.me/theorems/3d0d00a0-56cf-5c28-9d8e-fe070ab46751
-- title:
--   Constructible torsion sheaves on a noetherian affine scheme embed into finite pushforwards
-- statement:
--   For a noetherian ring $A$, every constructible torsion abelian sheaf on $(\operatorname{Spec}A)_{ét}$ embeds into a finite direct sum of sheaves $\pi_*\underline M$ with $\pi$ finite and $M$ a finite abelian group.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_20.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSections

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [CommRing A]

theorem WeilConjectures.Etale.Embed.finitePushforwardEmbeddingHyp [IsNoetherianRing A] : HenselPair.FinitePushforwardEmbeddingHyp A := by sorry
