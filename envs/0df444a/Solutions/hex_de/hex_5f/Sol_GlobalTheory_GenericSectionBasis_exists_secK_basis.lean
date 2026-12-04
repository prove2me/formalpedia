-- Prove2me | solution 1 for GlobalTheory.GenericSectionBasis.exists_secK_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:44:31.20064+00:00
-- url     : https://prove2.me/submissions/192dbe24-96a7-4ecc-b194-5a7633635fa9

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_88.hex_fd.Thm_GlobalTheory_GenericSectionBasis_hasBasis_field
import Theorems.hex_9c.hex_8d.Thm_GlobalTheory_GenericSectionBasis_iso_pow
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GenericSectionBasis
namespace GlobalTheory.GenericSectionBasis
theorem _root_.solution : SecBaseChangeSt → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (k : ℕ), 1 ≤ k → ∃ b : Fin (k ^ A.g) → U.SecK k, (∀ c : Fin (k ^ A.g) → FractionRing R, ∃ s : U.SecK k, (∀ j, (s).f j = ∑ i, resTop _ (scal (pullback.snd G.hom (jK R)) (c i)) * (b i).f j)) ∧ ∀ s : U.SecK k, ∃! c : Fin (k ^ A.g) → FractionRing R, (∀ j, (s).f j = ∑ i, resTop _ (scal (pullback.snd G.hom (jK R)) (c i)) * (b i).f j) := by
  intro hS R _ _ I D A G _ _ U k hk
  have e₁ : U.gen.inv.left ≫ U.gen.hom.left = 𝟙 _ := congrArg (fun q => q.left) U.gen.inv_hom_id
  have e₂ : U.gen.hom.left ≫ U.gen.inv.left = 𝟙 _ := congrArg (fun q => q.left) U.gen.hom_inv_id
  have H₁ := (hasBasis_field A k hS hk).pull A.isLB (φ' := fun _ => U.gen.hom.left) U.gen.hom.left U.gen.inv.left
    e₁ e₂ (fun _ => Category.comp_id _) _ (pullback.snd G.hom (jK R)) (Over.w U.gen.hom)
  obtain ⟨b, hb⟩ := H₁.of_iso (linComb_isLB _ U.LG.isLB _ _) (linComb_isLB _ A.isLB _ _)
    (iso_pow U.gen.hom.left U.gen.inv.left e₁ e₂ (pullback.fst G.hom (jK R)) U.ext k)
  exact ⟨b, fun c => exists_comb _ b c, hb⟩
end GlobalTheory.GenericSectionBasis
