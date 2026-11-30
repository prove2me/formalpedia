-- Prove2me | solution 1 for GlobalTheory.AffineCover.exists_cover_of_infinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:48.850957+00:00
-- url     : https://prove2.me/submissions/b01a05a6-af87-4aa8-b559-c398fea26511

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_AffineCover_exists_isAffineOpen_of_finite
import Theorems.hex_8e.hex_fb.Thm_GlobalTheory_AffineCover_exists_affine_le_coheight
import Theorems.hex_ef.hex_c4.Thm_GlobalTheory_AffineCover_coheight_le_of_smooth
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}
namespace GlobalTheory.AffineCover
theorem _root_.solution (K : Type) [Field K] [Infinite K] (P : PolAV (Spec (CommRingCat.of K))) :
    ∃ D : Fin (P.g + 1) → P.A.left.Opens, (∀ i, IsAffineOpen (D i)) ∧ ⨆ i, D i = ⊤ := by
  have := P.isAb.proper
  have : IsLocallyNoetherian P.A.left := LocallyOfFiniteType.isLocallyNoetherian P.A.hom
  have : CompactSpace P.A.left := QuasiCompact.compactSpace_of_compactSpace P.A.hom
  have : IsNoetherian P.A.left := ⟨⟩
  obtain ⟨N, -, m, s, hc, hs⟩ := P.ample ⊤ (isAffineOpen_top _)
  obtain ⟨D, hD, h⟩ := exists_affine_le_coheight (X := P.A.left) (fun F hF => by
    obtain ⟨D, hD, h⟩ := exists_isAffineOpen_of_finite
      (((P.A.hom ⁻¹ᵁ ⊤).ι ≫ P.A.hom).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
      (DVR.linComb_isLB P.L P.isLB _ _) s hc (fun i => (hs i).1) ((P.A.hom ⁻¹ᵁ ⊤).ι ⁻¹' F)
      (hF.preimage (P.A.hom ⁻¹ᵁ ⊤).ι.isOpenEmbedding.injective.injOn)
    exact ⟨_, hD.image_of_isOpenImmersion (P.A.hom ⁻¹ᵁ ⊤).ι, fun y hy =>
      ⟨⟨y, trivial⟩, h ⟨y, trivial⟩ hy, rfl⟩⟩) (P.g + 1)
  refine ⟨D, hD, top_le_iff.1 fun x _ => not_not.1 fun hx => ?_⟩
  have := (h x hx).trans (coheight_le_of_smooth P.A.hom P.smoothDim x)
  exact Nat.not_succ_le_self _ (by exact_mod_cast this)
end GlobalTheory.AffineCover
