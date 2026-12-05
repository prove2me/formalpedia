-- Prove2me | Theorems.hex_23.hex_6b.Thm_WeilConjectures_Etale_Embed_nonempty_specPres
-- name    : WeilConjectures.Etale.Embed.nonempty_specPres
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:22:02.790995+00:00
-- url     : https://prove2.me/theorems/236b6b57-fee0-5330-b997-cd763a267cc3
-- title:
--   Affine étale objects over $\operatorname{Spec}A$ are spectra of étale algebras
-- statement:
--   For a ring $A$ (universe $u$) and an étale object $V$ over $\operatorname{Spec}A$ with $V$ affine, there is an étale $A$-algebra $C$ with $V\cong\operatorname{Spec}C$ over $\operatorname{Spec}A$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_39.hex_10.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbedding

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Embed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [CommRing A]

theorem WeilConjectures.Etale.Embed.nonempty_specPres (V : (Spec (CommRingCat.of A)).Etale) [IsAffine V.left] : Nonempty (SpecPres V) := by sorry
