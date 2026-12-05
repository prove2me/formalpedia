-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TrC2.kap_natural
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:05.835541+00:00
-- url     : https://prove2.me/submissions/6d9fb47e-0a1c-4c3e-ac61-d75b326d4cb6

import Mathlib
import Definitions.hex_c2.hex_c8.Def_WeilConjectures_PoincareDuality_CurveDualityTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TrC2.kap_natural`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

/-- Naturality of the comparison of constant sheaves on a cover -/
theorem _root_.solution {M M' : Ab.{1}} (g : M ⟶ M') :
    (constantSheaf (smallEtaleSiteTopology (pullback (jCompl i) f)) Ab.{1}).map g ≫
        (kap i f M').inv =
      (kap i f M).inv ≫ (restr (pullback.fst (jCompl i) f)).map
        ((constantSheaf (smallEtaleSiteTopology (openCompl i).toScheme) Ab.{1}).map g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  change ((restrIsoPullback (pullback.fst (jCompl i) f)).hom.app _ ≫
      (constIso (pullback.fst (jCompl i) f) M).hom) ≫ _ =
    (restr (pullback.fst (jCompl i) f)).map _ ≫
      ((restrIsoPullback (pullback.fst (jCompl i) f)).hom.app _ ≫
        (constIso (pullback.fst (jCompl i) f) M').hom)
  rw [reassoc_of% ((restrIsoPullback (pullback.fst (jCompl i) f)).hom.naturality
    ((constantSheaf (smallEtaleSiteTopology (openCompl i).toScheme) Ab.{1}).map g)),
    Category.assoc]
  congr 1
  have hn := (smallEtalePullbackConstantIso (pullback.fst (jCompl i) f)).hom.naturality g
  simp only [Functor.comp_map] at hn
  exact hn.symm

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end C2

end WeilConjectures.PoincareDuality.TrC2
end

end
