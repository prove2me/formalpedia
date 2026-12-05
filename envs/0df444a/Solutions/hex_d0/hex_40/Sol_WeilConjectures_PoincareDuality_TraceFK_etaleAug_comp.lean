-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.etaleAug_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:36.410238+00:00
-- url     : https://prove2.me/submissions/22028d6c-14e0-48bf-9509-0abd502bffc8

import Mathlib
import Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
import Definitions.hex_dd.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionMate

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.etaleAug_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Sp (cAdjX)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem etaleAug_mate_readback {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    (M : Ab.{1}) :
    (shriekAdj j).homEquiv _ _ (etaleAug j M) = (restrConstIso j M).inv := by
  apply (Equiv.apply_eq_iff_eq_symm_apply _).2
  rw [Adjunction.homEquiv_counit]
  rfl

theorem restrConstIso_comp_inv {W V X : Scheme.{0}}
    (b : W ⟶ V) [Etale b] (a : V ⟶ X) [Etale a] (M : Ab.{1}) :
    (restrConstIso b M).inv ≫ (restr b).map (restrConstIso a M).inv ≫
        (restrCompIso b a).inv.app (const X M) = (restrConstIso (b ≫ a) M).inv := by
  have hcomp (T : SmallEtaleSite W) (x : M) :
      ((restrCompIso b a).inv.app (const X M)).hom.app (op T)
          (cst M ((etaleMap a).obj ((etaleMap b).obj T)) x) =
        cst M ((etaleMap (b ≫ a)).obj T) x := by
    change (const X M).obj.map ((etaleMapCompIso b a).hom.app T).op
      (cst M ((etaleMap a).obj ((etaleMap b).obj T)) x) = _
    exact cst_map M _ x
  apply ((cAdjX W).homEquiv M _).injective
  ext x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change ((restrCompIso b a).inv.app (const X M)).hom.app (op (termObj W))
      ((restrConstIso a M).inv.hom.app (op ((etaleMap b).obj (termObj W)))
        ((restrConstIso b M).inv.hom.app (op (termObj W)) (cst M (termObj W) x))) =
    (restrConstIso (b ≫ a) M).inv.hom.app (op (termObj W)) (cst M (termObj W) x)
  rw [restrConstIso_inv_cst, restrConstIso_inv_cst, hcomp, restrConstIso_inv_cst]

/-- Augmentations of generator sheaves compose -/
theorem _root_.solution {W V X : Scheme.{0}}
    (b : W ⟶ V) [Etale b] (a : V ⟶ X) [Etale a] (M : Ab.{1}) :
    genTransition a b M ≫ etaleAug a M = etaleAug (b ≫ a) M := by
  apply ((shriekAdj (b ≫ a)).homEquiv _ _).injective
  rw [genTransition_mate, etaleAug_mate_readback, etaleAug_mate_readback]
  exact restrConstIso_comp_inv b a M

end WeilConjectures.PoincareDuality.TraceFK
end

end
