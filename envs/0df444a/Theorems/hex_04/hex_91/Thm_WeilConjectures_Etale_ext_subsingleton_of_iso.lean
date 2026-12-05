-- Prove2me | Theorems.hex_04.hex_91.Thm_WeilConjectures_Etale_ext_subsingleton_of_iso
-- name    : WeilConjectures.Etale.ext_subsingleton_of_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:47:51.900402+00:00
-- url     : https://prove2.me/theorems/04911dc5-97eb-5c98-b6f8-9b68669713b9
-- title:
--   Vanishing of Ext out of a free sheaf is invariant under isomorphism of objects
-- statement:
--   Let $(\mathcal C,J)$ be a site with objects in universe $1$ and morphisms in universe $0$, with sheafification and Ext groups for abelian sheaves. If $U\cong U'$ and $\operatorname{Ext}^n(\mathbb Z[U'],F)=0$, then $\operatorname{Ext}^n(\mathbb Z[U],F)=0$.
--
--   **Formalization Note.** The statement sits in a section with an unused smooth curve $c:X\to\operatorname{Spec}k$; it plays no role.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) [HasSheafify J Ab.{1}]
variable [HasExt.{1} (Sheaf J Ab.{1})]

theorem WeilConjectures.Etale.ext_subsingleton_of_iso {U U' : C} (e : U ≅ U') (F : Sheaf J Ab.{1}) (n : ℕ)
    (h : Subsingleton (Abelian.Ext (freeSheaf J U') F n)) :
    Subsingleton (Abelian.Ext (freeSheaf J U) F n) := by sorry
