-- Prove2me | solution 1 for GlobalTheory.Segre.IsWideProduct.affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:20:41.797425+00:00
-- url     : https://prove2.me/submissions/15b5fefd-4d61-4713-9a9a-5ea98f2f1d30

import Mathlib
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineAndGeneratedOfWideProduct
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Theorems.hex_44.hex_d6.Thm_GlobalTheory_isAffine_and_generated_of_wide_product


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Segre
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {B Y : Scheme.{0}} {j : ℕ} {D : Fin j → Scheme.{0}} {s : Y ⟶ B}
    {d : ∀ i, D i ⟶ B} {pr : ∀ i, Y ⟶ D i}
namespace GlobalTheory.Segre
namespace IsWideProduct
theorem _root_.solution [IsAffine B] (h : IsWideProduct s d pr) (hD : ∀ i, IsAffine (D i)) :
    IsAffine Y ∧ ∀ A : Subring Γ(Y, ⊤), (∀ a, s.appTop.hom a ∈ A) →
      (∀ i a, (pr i).appTop.hom a ∈ A) → A = ⊤ := by
  obtain ⟨h₁, h₂⟩ := isAffine_and_generated_of_wide_product Γ(B, ⊤) j Y D (s ≫ B.isoSpec.hom)
    (fun i => d i ≫ B.isoSpec.hom) pr (fun i => by rw [← Category.assoc, h.1 i])
    (fun Z z f hf => by
      obtain ⟨g, ⟨hg₁, hg₂⟩, hu⟩ := h.2 Z (z ≫ B.isoSpec.inv) f (fun i => by
        rw [← hf i]; simp)
      refine ⟨g, ⟨by rw [← Category.assoc, hg₁]; simp, hg₂⟩, fun g' hg' => hu _ ⟨?_, hg'.2⟩⟩
      rw [← hg'.1]; simp) hD
  exact ⟨h₁, fun A hs hp => h₂ A (fun a => hs _) hp⟩
end IsWideProduct
end GlobalTheory.Segre
