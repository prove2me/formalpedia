-- Prove2me | Theorems.hex_38.hex_9f.Thm_WeilConjectures_Etale_TraceFlat_exists_split_section
-- name    : WeilConjectures.Etale.TraceFlat.exists_split_section
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:56:34.378159+00:00
-- url     : https://prove2.me/theorems/389f29fc-7954-5a2f-8071-ffd743b54ede
-- title:
--   A section of $f_*f^{*}F$ splits near a geometric point
-- statement:
--   Let $f:X\to Y$ be finite (universe $0$), $s$ a geometric point with algebraically closed field, $F$ on $Y_{ét}$, $V$ a neighbourhood of $s$ and $a\in(f_*f^{*}F)(V)$. There are a smaller neighbourhood $U$, open pieces $P_t\to U\times_YX$ indexed by the fibre points $t$ over $s$, pairwise disjoint and covering, each containing the lift of $t$, and sections $b_t$ of $F$ over $U$ such that $a|_U$ and the unit image of $b_t$ agree on $P_t$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for the sheaves and maps named here; they are expanded in this text.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

open WeilConjectures WeilConjectures.Etale
open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)
local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.exists_split_section (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : ToType ((H).obj.obj (op V))) :
    ∃ (U : Y.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) (g : U ⟶ V)
      (P : FibPt f s → X.Etale) (i : ∀ t, P t ⟶ (smallEtaleBaseChange f).obj U)
      (b : FibPt f s → ToType (F.obj.obj (op U)))
      (p : ∀ t, Spec (.of K) ⟶ (P t).left),
      (Scheme.pointSmallEtale s).fiber.map g u = x ∧
      (∀ t, IsOpenImmersion (i t).left) ∧
      (⋃ t, Set.range (i t).left = Set.univ) ∧
      (∀ t t', t ≠ t' → Disjoint (Set.range (i t).left) (Set.range (i t').left)) ∧
      (∀ t, p t ≫ (i t).left = (liftPt f s t u).left) ∧
      (∀ t, (G).obj.map (i t).op ((H).obj.map g.op a) =
        (G).obj.map (i t).op
          (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op U) (b t))) := by sorry
