-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Additivity.isZero_pullback_pushforward_shriek
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:50.551122+00:00
-- url     : https://prove2.me/submissions/6f5ff5fc-fa44-4330-b186-f155f5730090

import Mathlib
import Definitions.hex_f5.hex_4b.Def_WeilConjectures_TraceFormula_AdditivityCompactProj
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Additivity.isZero_pullback_pushforward_shriek`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

/-- Pulling back an extension by zero along a map missing its support gives zero -/
theorem _root_.solution {X' Y' Z W : Scheme.{0}} (σ : Y' ⟶ X') (i : Z ⟶ X')
    [IsClosedImmersion i] (j : W ⟶ Z) [IsOpenImmersion j] (H : SmallEtaleAbelianSheaf W)
    (hE : IsEmpty ↑(pullback (j ≫ i) σ)) :
    IsZero ((smallEtalePullback σ).obj ((smallEtalePushforward i).obj ((shriek j).obj H))) := by
  have h : IsPullback (pullback.fst i σ) (pullback.snd i σ) i σ := IsPullback.of_hasPullback i σ
  have : IsIso (bcMap h) := isIso_bcMap h
  let c := pullback.fst i σ
  have hE' : IsEmpty ↑(pullback j c) := by
    let m : pullback j c ⟶ pullback (j ≫ i) σ :=
      pullback.lift (pullback.fst j c) (pullback.snd j c ≫ pullback.snd i σ) (by
        rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
          Category.assoc])
    exact Function.isEmpty m.base
  refine IsZero.of_iso ?_ ((asIso (bcMap h)).app ((shriek j).obj H) ≪≫
    (smallEtalePushforward (pullback.snd i σ)).mapIso ((shriekBaseChangeIso j c).app H))
  exact Functor.map_isZero (smallEtalePushforward (pullback.snd i σ))
    ((shriek (pullback.snd j c)).map_isZero
      (isZero_of_isEmpty ((smallEtalePullback (pullback.fst j c)).obj H)))

end WeilConjectures.TraceFormula.Additivity
end

end
