-- Prove2me | solution 1 for WeilConjectures.Etale.pullPlusShriekComp_id_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:29:44.712839+00:00
-- url     : https://prove2.me/submissions/90356ee9-4d00-4893-9afe-93c0509579fc

import Mathlib
import Theorems.hex_98.hex_75.Thm_WeilConjectures_Etale_pullPlusShriekComp_id_left_gen
import Theorems.hex_84.hex_e7.Thm_WeilConjectures_Etale_shriekCompIso_id_left

attribute [local instance] WeilConjectures.Etale.sq1dShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pullPlusShriekComp_id_left`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

section Lecture

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Lecture

/-- Unit axiom for the composition of extensions by zero on $D^+$ -/
theorem _root_.solution {X T : Scheme.{0}} (u : X ⟶ T) [IsOpenImmersion u]
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    eqToHom (by simp only [Category.id_comp] :
        (pullPlus (shriek u)).obj K = (pullPlus (shriek (𝟙 X ≫ u))).obj K) ≫
        (pPSC (𝟙 X) u).hom.app K =
      (pullPlus (shriek u)).map ((shriekIdPlus X).inv.app K) := by
  have g := congr_app (pullPlusShriekComp_id_left_gen u (𝟙 X ≫ u) (Category.id_comp u)
    (shriekCompIso (𝟙 X) u) (shriekCompIso_id_left u)) K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at g
  erw [Category.comp_id] at g
  have h2 : (pPSC (𝟙 X) u).hom.app K =
      eqToHom (by simp only [Category.id_comp] :
        (pullPlus (shriek (𝟙 X ≫ u))).obj K = (pullPlus (shriek u)).obj K) ≫
        (pullPlus (shriek u)).map ((shriekIdPlus X).inv.app K) := by
    calc (pPSC (𝟙 X) u).hom.app K
        = (pPSC (𝟙 X) u).hom.app K ≫ (pullPlus (shriek u)).map ((shriekIdPlus X).hom.app K) ≫
            (pullPlus (shriek u)).map ((shriekIdPlus X).inv.app K) := by
          rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
          exact (Category.comp_id _).symm
      _ = _ := by
          rw [← Category.assoc]
          erw [g]
  rw [h2, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end WeilConjectures.Etale
end

end
