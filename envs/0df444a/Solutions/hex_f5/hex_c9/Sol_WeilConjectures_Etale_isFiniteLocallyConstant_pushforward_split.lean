-- Prove2me | solution 1 for WeilConjectures.Etale.isFiniteLocallyConstant_pushforward_split
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:35:30.941154+00:00
-- url     : https://prove2.me/submissions/d8710bf0-5500-4361-a258-19b532640644

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_59.hex_90.Def_WeilConjectures_Etale_SplitCoversHeavy
import Theorems.hex_77.hex_74.Thm_WeilConjectures_Etale_SplitCover_isIso_of_restr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isFiniteLocallyConstant_pushforward_split`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Biproduct

variable {C D : Type*}
  [Category* C]
  [Category* D]
  [Preadditive C]
  [Preadditive D]
  [HasFiniteBiproducts C]
  (G : C ⥤ D)
  [G.Additive]

end Biproduct

section Split

variable {X Y : Scheme.{u}}

variable {π : Y ⟶ X}

/-- Pushforward of a finite locally constant sheaf along a split cover -/
theorem _root_.solution (S : SplitCover π) {H : SmallEtaleAbelianSheaf Y}
    (hH : IsFiniteLocallyConstant H) :
    IsFiniteLocallyConstant ((smallEtalePushforward π).obj H) := by
  let g : Fin S.n → SmallEtaleAbelianSheaf Y :=
    fun k ↦ (smallEtalePushforward (S.σ k)).obj ((restr (S.σ k)).obj H)
  let e₁ : H ≅ ∏ᶜ g :=
    @asIso _ _ _ _ (biproduct.lift fun k ↦ (restrAdj (S.σ k)).unit.app H)
      (S.isIso_pushforwardDecomp H) ≪≫ biproduct.isoProduct g
  have : (smallEtalePushforward π).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction π).isRightAdjoint
  let e₂ : (smallEtalePushforward π).obj H ≅
      ∏ᶜ fun k ↦ (smallEtalePushforward π).obj (g k) :=
    (smallEtalePushforward π).mapIso e₁ ≪≫ PreservesProduct.iso (smallEtalePushforward π) g
  refine (isFiniteLocallyConstant_iso e₂).mpr ((flcProp X).prop_product fun k ↦ ?_)
  refine (isFiniteLocallyConstant_iso ((smallEtalePushforwardComp (S.σ k) π).app _)).mpr ?_
  exact isFiniteLocallyConstant_pushforward_of_eq_id _ (S.σ_π k)
    (isFiniteLocallyConstant_restr (S.σ k) hH)

end Split

end WeilConjectures.Etale
end

end
