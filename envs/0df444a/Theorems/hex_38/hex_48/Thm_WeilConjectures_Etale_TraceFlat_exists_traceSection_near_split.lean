-- Prove2me | Theorems.hex_38.hex_48.Thm_WeilConjectures_Etale_TraceFlat_exists_traceSection_near_split
-- name    : WeilConjectures.Etale.TraceFlat.exists_traceSection_near_split
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:23.816329+00:00
-- url     : https://prove2.me/theorems/384827d4-6f64-56c5-b33d-6ba81a8e2c84
-- title:
--   Trace sections exist near a point for a split finite flat morphism
-- statement:
--   Let $f:X\to Y$ be finite, flat and of finite presentation (universe $0$), $F$ an abelian sheaf on $Y_{ét}$, $U$ an étale $Y$-object and $u\in U$. With pieces $P_j$ of $U\times_YX$ and sections $a$, $b_j$ as in the light bundle, there are an étale $W\to U$ whose image contains $u$ and a section $c$ of $F$ over $W$ forming a trace section with $a|_W$.
--
--   **Formalization Note.** The Lean statement uses local notations, declared just above it, for $f^{*}F$, $f_*f^{*}F$, $V\times_YX$ and its projection to $V$; they are expanded in this text.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Théorème 6.2.3: trace morphism $\mathrm{Tr}_f:f_!f^*F\to F$ for quasi-finite separated flat morphisms of finite presentation, functorial, compatible with base change and composition, p. 270 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Mathlib
import Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local notation "Q" => smallEtaleBaseChange f
variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  (F : SmallEtaleAbelianSheaf Y)
local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.exists_traceSection_near_split {I : Type*} [Finite I]
    (U : Y.Etale) (u : U.left) {P : I → X.Etale} (i : ∀ j, P j ⟶ (Q).obj U)
    (hi : ∀ j, IsOpenImmersion (i j).left)
    (hc : ⋃ j, Set.range (i j).left = Set.univ)
    (hd : ∀ j k, j ≠ k → Disjoint (Set.range (i j).left) (Set.range (i k).left))
    (a : ToType ((H).obj.obj (op U))) (b : I → ToType (F.obj.obj (op U)))
    (ha : ∀ j, (G).obj.map (i j).op a = (G).obj.map (i j).op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op U) (b j))) :
    ∃ (W : Y.Etale) (k : W ⟶ U) (c : ToType (F.obj.obj (op W))),
      u ∈ Set.range k.left ∧ IsTraceSection f F ((H).obj.map k.op a) c := by sorry
