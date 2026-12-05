-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.natCard_cokernel_lt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:18.66446+00:00
-- url     : https://prove2.me/submissions/38e5ca62-d97c-4de1-a02b-b1d60e43f738

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.natCard_cokernel_lt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X : Scheme.{u}} {A B : Ab.{u + 1}}

/-- The cokernel of a nontrivial injection of finite groups is smaller -/
theorem _root_.solution [Finite (ToType A)] (f : B ⟶ A) (hf : Function.Injective f)
    (hB : Nontrivial (ToType B)) : Nat.card (ToType (cokernel f)) < Nat.card (ToType A) := by
  rw [Nat.card_congr (AddCommGrpCat.cokernelIsoQuotient f).addCommGroupIsoToAddEquiv.toEquiv]
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddMonoidHom.range f.hom)
  have hr : Nat.card (AddMonoidHom.range f.hom) = Nat.card (ToType B) :=
    (Nat.card_congr (AddMonoidHom.ofInjective (f := f.hom) hf).toEquiv).symm
  have hBpos : 1 < Nat.card (ToType B) := by
    have : Finite (ToType B) := Finite.of_injective _ hf
    exact Finite.one_lt_card
  have hApos : 0 < Nat.card (ToType A) := Nat.card_pos
  rw [hr] at h
  change Nat.card (ToType A ⧸ AddMonoidHom.range f.hom) < Nat.card (ToType A)
  rcases Nat.eq_zero_or_pos (Nat.card (ToType A ⧸ AddMonoidHom.range f.hom)) with h0 | h0
  · omega
  · nlinarith

end WeilConjectures.TraceFormula.Finiteness
end

end
