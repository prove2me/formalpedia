-- Prove2me | Theorems.hex_05.hex_d8.Thm_WeilConjectures_PoincareDuality_exists_compactified_nbhd
-- name    : WeilConjectures.PoincareDuality.exists_compactified_nbhd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:15.654624+00:00
-- url     : https://prove2.me/theorems/05d8e144-cebe-5cc1-a615-477aa110fedd
-- title:
--   Compactified neighbourhoods on a curve
-- statement:
--   Let $U\subset X$ be open in a proper scheme with $U$ a smooth curve, and $V\to U$ étale with a point $v$. There are an affine open $V_1\ni v$ of $V$, a smooth proper integral curve $C$ with a finite closed $D$, an isomorphism of $V_1$ with $C\setminus D$, and a finite $f:C\to X$ compatible with the maps to $X$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, proof of Lemma 1.14 for curves, p. 146 (PDF p. 162): an étale neighbourhood of a point of a curve and smooth compactifications with a finite flat map between them. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]
include g

theorem WeilConjectures.PoincareDuality.exists_compactified_nbhd [SmoothOfRelativeDimension 1 (jCompl i ≫ g)] {V : Scheme.{0}}
    (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (v : V) :
    ∃ (V₁ : Scheme.{0}) (h₁ : V₁ ⟶ V) (_ : IsOpenImmersion h₁) (C : Scheme.{0})
      (d : C ⟶ Spec (.of K)) (_ : IsIntegral C) (_ : IsProper d) (_ : SmoothOfRelativeDimension 1 d)
      (D : Scheme.{0}) (iD : D ⟶ C) (_ : IsClosedImmersion iD) (_ : IsFinite (iD ≫ d))
      (e : V₁ ⟶ (openCompl iD).toScheme) (_ : IsIso e) (f : C ⟶ Xb) (_ : IsFinite f),
      IsAffine V₁ ∧ v ∈ Set.range h₁ ∧ e ≫ jCompl iD ≫ f = h₁ ≫ j ≫ jCompl i := by sorry
