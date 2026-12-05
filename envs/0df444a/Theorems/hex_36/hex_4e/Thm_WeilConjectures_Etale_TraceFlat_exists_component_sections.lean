-- Prove2me | Theorems.hex_36.hex_4e.Thm_WeilConjectures_Etale_TraceFlat_exists_component_sections
-- name    : WeilConjectures.Etale.TraceFlat.exists_component_sections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:25.113484+00:00
-- url     : https://prove2.me/theorems/364e23f1-1beb-57b5-9dcd-42540549cd10
-- title:
--   Stalk components of a section of $f_*f^{*}F$ are germs of sections
-- statement:
--   Let $f:X\to Y$ be a finite morphism of schemes (universe $0$), $F$ an abelian sheaf on $Y_{ét}$, $s$ a geometric point with algebraically closed field, $V$ an étale neighbourhood of $s$ and $a\in(f_*f^{*}F)(V)$. There are a smaller neighbourhood $U$ and sections $b_t$ of $F$ over $U$, one for each fibre point $t$ over $s$, whose germs are the components of the germ of $a$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for $f^{*}F$, $f_*f^{*}F$, $V\times_YX$ and its projection to $V$; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)
local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.exists_component_sections (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : ToType ((H).obj.obj (op V))) :
    ∃ (U : Y.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) (g : U ⟶ V)
      (b : ∀ _ : FibPt f s, ToType (F.obj.obj (op U))),
      (Scheme.pointSmallEtale s).fiber.map g u = x ∧
      ∀ t, (Scheme.pointSmallEtale s).toPresheafFiber U u F.obj (b t) =
        traceComponent f s F t ((Scheme.pointSmallEtale s).toPresheafFiber V x (H).obj a) := by sorry
