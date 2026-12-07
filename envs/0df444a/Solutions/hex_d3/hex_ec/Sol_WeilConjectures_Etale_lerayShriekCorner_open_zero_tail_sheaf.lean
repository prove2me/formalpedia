-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_open_zero_tail_sheaf
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T09:02:39.968478+00:00
-- url     : https://prove2.me/submissions/5ba1ade7-042d-458d-8b43-778e2a11c9eb

import Mathlib
import Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso
import Theorems.hex_dd.hex_44.Thm_WeilConjectures_Etale_pullPlusShriekComp_single

attribute [local instance] WeilConjectures.Etale.r2cShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_open_zero_tail_sheaf`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso shriekHigherNatIso)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- End of the corner computation with trivial first step, on a sheaf -/
theorem _root_.solution {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) (F : SmallEtaleAbelianSheaf X) (n : ℕ) :
    (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map ((derivedPush q).map
        ((pPSC ι k).hom.app ((Sp (SmallEtaleAbelianSheaf X) 0).obj F) ≫
          (pullPlus (shriek k)).map ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((Sp _ 0).obj F))) ≫
          (pullPlus (shriek k)).map (((pushIdPlus Y).app ((pullPlus (shriek ι)).obj ((Sp _ 0).obj F)) ≪≫
            (exactPlusSingleNatIso (shriek ι) 0).app F).hom) ≫
          (exactPlusSingleNatIso (shriek k) 0).hom.app ((shriek ι).obj F) ≫
          (Sp (SmallEtaleAbelianSheaf Q) 0).map
            ((shriek k).map ((sH 0 : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((shriek ι).obj F))) ≫
          (exactPlusSingleNatIso (shriek k) 0).inv.app
            ((Hp (SmallEtaleAbelianSheaf Y) 0).obj ((Sp (SmallEtaleAbelianSheaf Y) 0).obj ((shriek ι).obj F))) ≫
          (pullPlus (shriek k)).map ((Sp (SmallEtaleAbelianSheaf Y) 0).map
            ((sH 0 : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj F))) ≫
          (pullPlus (shriek k)).map ((Sp (SmallEtaleAbelianSheaf Y) 0).map
            ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj F))))) ≫
      (shriekHigherNatIso k q n).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj F) =
    (shriekHigherNatIso (ι ≫ k) q n).hom.app F ≫
      (higherDirectImage q n).map ((shriekCompIso ι k).hom.app F) ≫
      (RfShriek.higher k q n).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj F) ≫
          (rfShriekZeroObjIso ι F).inv) := by
  rw [show (rfShriekZeroObjIso ι F).inv = 𝟙 _ from rfl, Category.comp_id]
  let θ := WeilConjectures.PoincareDuality.TraceFK.rightDerivedPlusReadNatIso (smallEtalePushforward q) n ≪≫
    (WeilConjectures.PoincareDuality.TraceFK.higherDirectImageRightDerivedNatIso q n).symm
  have hsh : ∀ {Z : Scheme.{0}} (j : Z ⟶ Q) [IsOpenImmersion j] (A : SmallEtaleAbelianSheaf Z),
      (shriekHigherNatIso j q n).hom.app A =
        (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map ((derivedPush q).map
          ((exactPlusSingleNatIso (shriek j) 0).hom.app A)) ≫ θ.hom.app ((shriek j).obj A) := by
    intro Z j _ A
    simp [shriekHigherNatIso, θ]
  rw [hsh, hsh]
  have hR : θ.hom.app ((shriek (ι ≫ k)).obj F) ≫ (higherDirectImage q n).map ((shriekCompIso ι k).hom.app F) ≫
      (RfShriek.higher k q n).map
        (((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj F) :
            (shriek ι).obj F ⟶ (higherDirectImage (𝟙 Y) 0).obj ((shriek ι).obj F)) :
          (shriek ι).obj F ⟶ (RfShriek.higher ι (𝟙 Y) (2 * 0)).obj F) =
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map ((derivedPush q).map ((Sp (SmallEtaleAbelianSheaf Q) 0).map
        ((shriekCompIso ι k).hom.app F))) ≫
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map ((derivedPush q).map ((Sp (SmallEtaleAbelianSheaf Q) 0).map
        ((shriek k).map ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj F))))) ≫
      θ.hom.app ((shriek k).obj ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj F)) := by
    have := θ.hom.naturality ((shriekCompIso ι k).hom.app F ≫ (shriek k).map
      ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj F)))
    simp only [Functor.map_comp, Category.assoc] at this
    exact this.symm
  rw [Category.assoc, hR]
  simp only [← Category.assoc]
  congr 1
  simp only [← Functor.map_comp]
  congr 2
  simp only [Category.assoc, Iso.trans_hom, Iso.app_hom]
  rw [← Functor.map_comp_assoc (pullPlus (shriek k)), Iso.inv_hom_id_app_assoc]
  have n1 := (exactPlusSingleNatIso (shriek k) 0).inv.naturality
    ((sH 0 : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((shriek ι).obj F))
  have n2 := (exactPlusSingleNatIso (shriek k) 0).hom.naturality
    ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj F))
  simp only [Functor.comp_map] at n1 n2
  rw [reassoc_of% n1]
  rw [← Functor.map_comp_assoc (pullPlus (shriek k)), ← Functor.map_comp (Sp (SmallEtaleAbelianSheaf Y) 0),
    Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [Iso.hom_inv_id_app_assoc]
  erw [n2]
  erw [reassoc_of% (pullPlusShriekComp_single ι k F 0)]

end WeilConjectures.Etale
end

end
