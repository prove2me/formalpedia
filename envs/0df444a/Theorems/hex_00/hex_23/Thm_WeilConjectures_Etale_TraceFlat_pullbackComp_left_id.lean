-- Prove2me | Theorems.hex_00.hex_23.Thm_WeilConjectures_Etale_TraceFlat_pullbackComp_left_id
-- name    : WeilConjectures.Etale.TraceFlat.pullbackComp_left_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:20.036088+00:00
-- url     : https://prove2.me/theorems/0023b153-f715-5913-97b7-d9a86b3bde0c
-- title:
--   The pullback composition isomorphism for an identity
-- statement:
--   For $f:X\to Y$ (universe $0$), the composition isomorphism $(\mathrm{id}\circ f)^{*}\cong\mathrm{id}^{*}f^{*}$, transported along $\mathrm{id}\circ f=f$, is the inverse of the unitor built from $\mathrm{id}^{*}\cong\mathrm{id}$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
local notation "PB" => smallEtalePullback
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.pullbackComp_left_id {X Y : Scheme.{0}} (f : X ⟶ Y) :
    eqToHom (congrArg (fun a : X ⟶ Y ↦ PB a) (Category.id_comp f).symm) ≫
      (smallEtalePullbackComp (𝟙 X) f).hom =
    (Functor.isoWhiskerLeft (PB f) (smallEtalePullbackId X) ≪≫
      Functor.rightUnitor (PB f)).inv := by sorry
