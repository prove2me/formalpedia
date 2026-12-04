-- Prove2me | solution 1 for GlobalTheory.AmpleDescent.isAmpleLB_of_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:45:38.011192+00:00
-- url     : https://prove2.me/submissions/87d48923-0411-4ddf-a696-5aee11c51736

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_bd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProperRelAmpleKTrivOfFieldExtension
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_3e.hex_5e.Thm_GlobalTheory_FlatSec_exists_comb_of_flat
import Theorems.hex_21.hex_9d.Thm_GlobalTheory_IsAmpleLB_isAffineOpen_nonzeroLocus
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_63.hex_7e.Thm_GlobalTheory_isAffineOpen_nonzeroLocus
import Theorems.hex_e7.hex_5f.Thm_GlobalTheory_isAffine_of_isPullback_of_flat_surjective
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_lbIso_lbPow_pull
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_nonzeroLocus_secPowPull
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpleDescent
namespace GlobalTheory.AmpleDescent
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') [Flat (specOf g)]
    [Surjective (specOf g)] {X X' : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    {f : X ⟶ Spec (CommRingCat.of R)} {π : X' ⟶ X} {f' : X' ⟶ Spec (CommRingCat.of R')} [UniversallyClosed f']
    (H : IsPullback π f' f (specOf g)) {L : LB X} (hL : L.IsLB) (h : IsAmpleLB (L.pull π)) : IsAmpleLB L := by
  have hg : g.Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).1 (inferInstance : Flat (specOf g))
  have : Surjective π := MorphismProperty.of_isPullback (P := @Surjective) H.flip inferInstance
  refine ⟨hL, inferInstance, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := π.surjective x
  obtain ⟨n, hn, s, hs, -⟩ := h.exists_affine z
  have hM := isLB_lbPow hL n
  obtain ⟨σ, hσ⟩ := exists_sec_nonzeroLocus_eq_of_lbIso (LB.isLB_pull hM π) (isLB_lbPow h.isLB n)
    (lbIso_lbPow_pull hL π n).symm s
  obtain ⟨m, c, u, hu⟩ := FlatSec.exists_comb_of_flat R R' g hg X f X' π f' H _ hM σ
  obtain ⟨k, hk⟩ := exists_chart hM (π z)
  have hz : IsUnit (gs (𝟙 X') z _ (σ.f fun _ => k)) :=
    (mem_nonzeroLocus_iff_isUnit σ (k := fun _ => k) (mem_pull.2 hk)).1 (hσ.ge hs)
  rw [hu z k hk] at hz
  obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum hz
  refine ⟨n, hn, u j, (mem_nonzeroLocus_iff_pull (u j) π z hk).2 (isUnit_of_mul_isUnit_right hj), ?_⟩
  have ha := h.isAffineOpen_nonzeroLocus f' hn (secPowPull (u j) π)
  rw [nonzeroLocus_secPowPull] at ha
  have : IsAffine (π ⁻¹ᵁ nonzeroLocus (u j)) := ha
  exact isAffine_of_isPullback_of_flat_surjective
    ((isPullback_morphismRestrict π (nonzeroLocus (u j))).paste_vert H)
end GlobalTheory.AmpleDescent
