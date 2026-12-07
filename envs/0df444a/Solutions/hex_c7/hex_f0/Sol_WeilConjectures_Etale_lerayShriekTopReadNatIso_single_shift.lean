-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekTopReadNatIso_single_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:20.312566+00:00
-- url     : https://prove2.me/submissions/d66f1d5d-14e8-4a51-9ed9-b88c6ef90a2a

import Mathlib
import Definitions.hex_d6.hex_dd.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoSingleShiftDefs
import Theorems.hex_31.hex_0e.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_single_deg
import Theorems.hex_73.hex_ec.Thm_WeilConjectures_Homological_ShiftStep_singleRead_pullPlus
import Theorems.hex_85.hex_71.Thm_WeilConjectures_Homological_topReadShiftIso_heq

attribute [local instance] WeilConjectures.Etale.tzjShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekTopReadNatIso_single_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective rfShift)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso lerayShriekTopReadNatIso rightDerivedSingleHomologyNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Top reading of a diagram in degree $n$ through the shifted reading -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (n : ℕ)
    [∀ x, ((G ⋙ Sp _ (n : ℤ)).obj x).IsLE (n : ℤ)]
    [∀ x, (((G ⋙ Sp _ (n : ℤ)) ⋙ pullPlus (shriek j)).obj x).IsLE (n : ℤ)]
    (h₁ : ∀ (x : D) (i : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ i).obj ((G ⋙ Sp _ (n : ℤ)).obj x)) = 0)
    (x : D) :
    (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ (G ⋙ Sp _ (n : ℤ)) n h₁).hom.app x ≫
        (Hp _ (2 * (d : ℤ))).map ((derivedPush p).map ((Sp _ 0).map ((shriek j).map
          ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app (G.obj x))))) =
      (ShiftStep.singleRead (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j)))
          (rfShift (smallEtalePushforward p))) n (2 * d)).hom.app (G.obj x) ≫
        (Hp _ ((2 * d : ℕ) : ℤ)).map ((smallEtalePushforward p).rightDerivedFunctorPlus.map
          ((exactPlusSingleNatIso (shriek j) 0).hom.app (G.obj x))) := by
  rw [lerayShriekTopReadNatIso_single_deg j p hp d ℓ hd hℓ G n h₁ x]
  have nat : (Hp _ ((n : ℤ) + 2 * (d : ℤ))).map ((derivedPush p).map ((Sp _ (n : ℤ)).map ((shriek j).map
        ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app (G.obj x))))) ≫
      (topReadShiftIso (smallEtalePushforward p) n d).hom.app ((shriek j).obj (G.obj x)) =
      (topReadShiftIso (smallEtalePushforward p) n d).hom.app
          ((shriek j).obj ((Hp _ (n : ℤ)).obj ((G ⋙ Sp _ (n : ℤ)).obj x))) ≫
        (Hp _ (2 * (d : ℤ))).map ((derivedPush p).map ((Sp _ 0).map ((shriek j).map
          ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app (G.obj x))))) :=
    (topReadShiftIso (smallEtalePushforward p) n d).hom.naturality _
  have hT : topReadShiftIso (smallEtalePushforward p) n d =
      rightDerivedSingleHomologyNatIso (smallEtalePushforward p) n (2 * d) :=
    eq_of_heq (topReadShiftIso_heq _ n d)
  have hI := ShiftStep.singleRead_pullPlus (shriek j) (smallEtalePushforward p) (G.obj x) n (2 * d)
  have hc : (Hp _ ((n : ℤ) + 2 * (d : ℤ))).map ((derivedPush p).map ((Sp _ (n : ℤ)).map ((shriek j).map
        ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).inv.app (G.obj x))))) ≫
      (Hp _ ((n : ℤ) + 2 * (d : ℤ))).map ((derivedPush p).map ((Sp _ (n : ℤ)).map ((shriek j).map
        ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app (G.obj x))))) = 𝟙 _ := by
    simp only [← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← nat, reassoc_of% hc, hT]
  exact hI

end WeilConjectures.Etale
end

end
